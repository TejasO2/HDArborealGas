import ArborealGas.Forest
import ArborealGas.LatticePath
import ArborealGas.FieldLimits
import ArborealGas.Density
import ArborealGas.Paths
import ArborealGas.Convolution
import ArborealGas.Counting
import ArborealGas.LatticeBoxes
import ArborealGas.LatticeKernel
import ArborealGas.Measurability
import ArborealGas.LatticePressure
import ArborealGas.CountMeasurable
import ArborealGas.OneEnded
import ArborealGas.DiffuseLimit
import ArborealGas.PathInsertion
import ArborealGas.GibbsSpecification
import ArborealGas.TorusPathInsertion
import ArborealGas.MarkedTorus
import ArborealGas.LatticeDecay

/-!
# A conditional theorem for the high-dimensional arboreal gas

The inputs explicitly record the periodic results, the ergodic decomposition,
and the interface with the Gibbs specification.
-/

namespace ArborealGas

open MeasureTheory
open Filter
open scoped BigOperators ENNReal Topology

/-- The order of limits from the periodic external-field estimates. -/
def FieldVolumeLimit (f : ℝ → ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ h, 0 < h → h < η →
    ∃ N, ∀ n ≥ N, |f h n - L| < ε

/-- The literature limits, for one fixed torus scale and inverse temperature.
The finite comparisons use the actual marked torus law. -/
structure PeriodicData (d : ℕ) (β : ℝ) (scale : TorusScale) where
  dimension : 5 ≤ d
  qField : ℝ → ℝ
  q : ℝ
  tauField : ℝ → Lattice d → ℝ
  tauLimit : Lattice d → ℝ
  C : ℝ
  thetaPos : 0 < 1 - q
  qLimit : ∀ ε > 0, ∃ η > 0, ∀ h, 0 < h → h < η → |qField h - q| < ε
  oneSite : ∀ h > 0, ∀ ε > 0, ∃ N, ∀ n ≥ N,
    |periodicPattern scale d β h n {0} - qField h| < ε
  tauVolumeLimit : ∀ x h, 0 < h → ∀ ε > 0, ∃ N, ∀ n ≥ N,
    |periodicTwoPoint scale d β h n x - tauField h x| < ε
  tauFieldLimit : ∀ x ε, 0 < ε → ∃ η > 0, ∀ h, 0 < h → h < η →
    |tauField h x - tauLimit x| < ε
  tauBound : ∀ x, tauLimit x ≤ C * latticeKernel x
  CNonneg : 0 ≤ C
  starStability : WeightedForestStarStability
  negativeAssociation : StrongRayleighNegativeAssociation

namespace PeriodicData

variable {d : ℕ} {β : ℝ} {scale : TorusScale}

noncomputable abbrev p (_ : PeriodicData d β scale) := periodicPattern scale d β
noncomputable abbrev tau (_ : PeriodicData d β scale) := periodicTwoPoint scale d β

theorem pRange (P : PeriodicData d β scale) (h : ℝ) (n : ℕ) (S : Finset (Lattice d)) :
    0 ≤ P.p h n S ∧ P.p h n S ≤ 1 := periodicPattern_range scale d β h n S

theorem oneSiteMeasurable (P : PeriodicData d β scale) (n : ℕ) :
    Measurable (fun h => P.p h n {0}) := measurable_periodicPattern scale d β n {0}

/-- The field limit is only specified for positive fields. Extend it by
zero elsewhere to obtain the measurable function used in the pressure argument. -/
noncomputable def measurableField (P : PeriodicData d β scale) (h : ℝ) : ℝ :=
  if 0 < h then P.qField h else 0

theorem measurable_measurableField (P : PeriodicData d β scale) :
    Measurable P.measurableField :=
  measurable_positive_field_limit (fun n h => P.p h n {0}) _ P.oneSiteMeasurable P.oneSite

/-- Negative association of the mark marginal gives the pattern bound
once projection is injective on the union of the tested sites. -/
theorem disjointProduct (P : PeriodicData d β scale) (hβ : 0 < β)
    (U W : Finset (Lattice d)) (hUW : Disjoint U W) (h : ℝ) (hh : 0 < h) :
    ∃ N, ∀ n ≥ N, P.p h n (U ∪ W) ≤ P.p h n U * P.p h n W := by
  obtain ⟨N, hN⟩ := torusSite_injOn_eventually scale (U ∪ W)
  exact ⟨N, fun n hn => periodicPattern_product_of_injOn scale d n β h P.starStability
    P.negativeAssociation hβ hh hUW (hN n hn)⟩

theorem tauConvergence (P : PeriodicData d β scale) (x : Lattice d) :
    FieldVolumeLimit (fun h n => P.tau h n x) (P.tauLimit x) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨η, hη, hsmall⟩ := P.tauFieldLimit x (ε / 2) hhalf
  refine ⟨η, hη, fun h hh hlt => ?_⟩
  obtain ⟨N, hN⟩ := P.tauVolumeLimit x h hh (ε / 2) hhalf
  refine ⟨N, fun n hn => ?_⟩
  have h₁ := abs_lt.mp (hN n hn)
  have h₂ := abs_lt.mp (hsmall h hh hlt)
  apply abs_lt.mpr
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

end PeriodicData

/-- The pointwise spatial ergodic theorem applied to the indicator of
percolation at the origin and averaged over centered lattice cubes. -/
def SpatialErgodicInput {d : ℕ} : Prop :=
  ∀ μ : Measure (Configuration d), IsProbabilityMeasure μ →
    TranslationInvariantLaw μ → TranslationErgodicLaw μ →
    ∀ᵐ ω ∂μ, Tendsto (fun r => infiniteSiteFraction r ω) atTop
      (𝓝 (μ.real (percolatesAt 0)))

/-- The pressure and boundary comparisons still used in each component. -/
structure ErgodicComparison {d : ℕ} {β : ℝ} {scale : TorusScale}
    (P : PeriodicData d β scale) (μ : Measure (Configuration d)) where
  pressureError : ℝ → ℕ → ℝ
  pressureErrorLimit : ∀ h > 0, Tendsto (pressureError h) atTop (𝓝 0)
  pressureJensen : ∀ h > 0, ∀ n, rootTreePressure μ h ≤
    periodicPressure (fun s => P.p s n {0}) h + pressureError h n
  /-- Constant-field probabilities in the random quotient, averaged with the
  same normalization as the compact field. The first set fixes the common
  translation window and the second is the set tested inside it. -/
  boundaryAvg : ℝ → ℕ → ℕ → ℕ → Finset (Lattice d) → Finset (Lattice d) → ℝ
  comparisonConstant : Finset (Lattice d) → ℝ
  comparisonNonneg : ∀ S, 0 ≤ comparisonConstant S
  weightedComparison : ∀ h, 0 < h → ∀ m, ∃ R, ∀ r ≥ R, ∀ S, ∃ N, ∀ n ≥ N,
    boundaryAvg h m r n S S ≤ diffuseLocalProbability μ m r S ∧
    diffuseLocalProbability μ m r S ≤ boundaryAvg h m r n S S +
      comparisonConstant S * ∑ i ∈ S, (diffuseLocalProbability μ m r {i} - boundaryAvg h m r n S {i})
  boundaryError : ∀ h, 0 < h → ∀ m r S U, U ⊆ S → ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N,
    |boundaryAvg h m r n S U - P.p h n U| < ε

/-- Halberstam and Hutchcroft's Theorem 1.4 for stationary wired Gibbs laws.
Each vertex of an infinite tree starts a unique infinite simple path. -/
def OneEndedInput {d : ℕ} : Prop :=
  ∀ β (μ : Measure (Configuration d)), IsWiredGibbs β μ → TranslationInvariantLaw μ →
    ∀ᵐ ω ∂μ, HasOneEndedTrees ω

/-- The data used in the connection bounds for an ergodic Gibbs law. -/
structure ErgodicData {d : ℕ} {β : ℝ} {scale : TorusScale}
    (P : PeriodicData d β scale) (μ : Measure (Configuration d))
    extends ErgodicComparison P μ where
  wired : IsWiredGibbs β μ
  stationary : TranslationInvariantLaw μ
  ergodic : TranslationErgodicLaw μ
  noTwoInfiniteSides : ∀ᵐ ω ∂μ, HasNoTwoInfiniteSides ω
  spatial : ∀ᵐ ω ∂μ, Tendsto (fun r => infiniteSiteFraction r ω) atTop
    (𝓝 (μ.real (percolatesAt 0)))

theorem ErgodicData.probability {d : ℕ} {β : ℝ} {scale : TorusScale}
    {P : PeriodicData d β scale} {μ : Measure (Configuration d)} (H : ErgodicData P μ) :
    IsProbabilityMeasure μ := H.wired.2.1

theorem ErgodicData.forest {d : ℕ} {β : ℝ} {scale : TorusScale}
    {P : PeriodicData d β scale} {μ : Measure (Configuration d)} (H : ErgodicData P μ) :
    ∀ᵐ ω ∂μ, IsLatticeForest ω := H.wired.2.2.1

/-- The finite-pattern identification and both finite-connection bounds. -/
theorem finiteConnections {d : ℕ} {β : ℝ} {scale : TorusScale} {P : PeriodicData d β scale}
    {μ : Measure (Configuration d)} (H : ErgodicData P μ) (hβ : 0 ≤ β) :
    μ.real (percolatesAt (0 : Lattice d)) = 1 - P.q ∧
    IteratedApprox P.p (δ μ) ∧
    (∀ a b, finiteTwoPoint μ a b ≤ P.tauLimit (b - a)) ∧
    (∀ a u v b, μ.real (twoFinite a u v b) ≤ finiteTwoPoint μ a u * finiteTwoPoint μ b v) := by
  letI : IsProbabilityMeasure μ := H.probability
  have hpressure : δ μ {0} ≤ P.q :=
    rootDensity_le_periodic_of_eps μ (fun n h => P.p h n {0}) P.measurableField P.q
      P.oneSiteMeasurable P.measurable_measurableField (fun n s _ => P.pRange s n {0})
      (fun h hh => by simpa [PeriodicData.measurableField, hh] using P.oneSite h hh)
      (fun ε hε => by
        obtain ⟨η, hη, hh⟩ := P.qLimit ε hε
        exact ⟨η, hη, fun h hpos hlt => by
          simpa [PeriodicData.measurableField, hpos] using hh h hpos hlt⟩)
      H.pressureError H.pressureErrorLimit H.pressureJensen
  have hK (S : Finset (Lattice d)) : 0 ≤ H.comparisonConstant S * S.card :=
    mul_nonneg (H.comparisonNonneg S) (Nat.cast_nonneg _)
  have hcompact := compactFieldComparison_of_weightedAverages
    H.comparisonConstant H.comparisonNonneg H.weightedComparison H.boundaryError
    (by
      intro h hh i ε hε
      obtain ⟨N, hN⟩ := P.oneSite h hh ε hε
      refine ⟨N, fun n hn => ?_⟩
      simpa only [periodicPattern_singleton scale d β h n i] using hN n hn)
  have hθ : 0 < 1 - δ μ {0} := by linarith [P.thetaPos, hpressure]
  have hsqueeze := finiteSetSqueeze_of_diffuse hK
    (stationary_finite_density H.stationary (measurableSet_percolatesAt 0))
    (diffuseApprox_of_normalizedLimit hθ
      (diffuseRadiusApprox_of_spatialErgodic
        (by have := P.dimension; omega) μ H.stationary H.spatial)) hcompact
  obtain ⟨hq, happ⟩ :=
    identifyFiniteSets P.p (δ μ) P.qField P.q (δ μ {0}) 0
      (fun S => H.comparisonConstant S * S.card)
      hK hpressure P.qLimit rfl P.oneSite hsqueeze
  have hρ := density_identity μ (measurableSet_percolatesAt 0)
  have hrange (S : Finset (Lattice d)) : 0 ≤ δ μ S ∧ δ μ S ≤ 1 := by
    refine ⟨measureReal_nonneg, ?_⟩
    simpa [δ] using (measureReal_mono (μ := μ) (Set.subset_univ (separatedFinite S)))
  have hprod := disjointSetProduct P.pRange hrange happ (P.disjointProduct H.wired.1)
  have hpath (a b : Lattice d) :=
    pathSum_le_of_periodic happ pathSites (pathWeight β) (fun _ => pow_nonneg hβ _)
      (fun h n => P.tau h n (b - a)) (P.tauLimit (b - a))
      (P.tauConvergence (b - a))
      (fun s h _ => periodicPattern_pathList_eventually scale β hβ a b s h)
  refine ⟨by linarith, happ, ?_, ?_⟩
  · intro a b
    exact (H.wired.finiteTwoPoint_latticePaths a b).le.trans (hpath a b).2
  · intro a u v b
    rw [H.wired.twoFinite_latticePaths a u v b,
      H.wired.finiteTwoPoint_latticePaths a u, H.wired.finiteTwoPoint_latticePaths b v]
    exact twoPathSum_le (δ μ) (fun S => (hrange S).1) hprod
      pathSites pathSites (pathWeight β) (pathWeight β)
      (fun _ => pow_nonneg hβ _) (fun _ => pow_nonneg hβ _)
      (hpath a u).1 (hpath b v).1

/-- Equation (7) of the manuscript, with an explicit constant in terms of the
periodic two-point bound. -/
theorem farTwoFinite {d : ℕ} {β : ℝ} {scale : TorusScale} {P : PeriodicData d β scale}
    {μ : Measure (Configuration d)} (H : ErgodicData P μ) (hβ : 0 ≤ β)
    (x u v : Lattice d) (hadj : nearestNeighbour u v) (hfar : 2 * ‖x‖ < ‖u‖) :
    μ.real (twoFinite 0 u v x) ≤
      P.C ^ 2 * (3 : ℝ) ^ ((d : ℝ) - 2) * (1 + ‖u‖) ^ (4 - 2 * (d : ℝ)) := by
  obtain ⟨_, _, htau, hdouble⟩ := finiteConnections H hβ
  have hsingle a b := (htau a b).trans (P.tauBound (b - a))
  have hu : finiteTwoPoint μ 0 u ≤ P.C * latticeKernel u := by simpa using hsingle 0 u
  have hv := hsingle x v
  calc
    μ.real (twoFinite 0 u v x) ≤ finiteTwoPoint μ 0 u * finiteTwoPoint μ x v :=
      hdouble 0 u v x
    _ ≤ (P.C * latticeKernel u) * (P.C * latticeKernel (v - x)) :=
      mul_le_mul hu hv measureReal_nonneg (mul_nonneg P.CNonneg (latticeKernel_nonneg u))
    _ = P.C ^ 2 * (latticeKernel u * latticeKernel (v - x)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg P.C)
      exact latticeKernel_product_far (by have := P.dimension; omega) u v x
        (norm_sub_le_one_of_coordinate_neighbour u v hadj) hfar

/-- A common convolution bound in all ergodic components, with constants
controlled by the dimension, the inverse temperature and the periodic estimate. -/
theorem infiniteConnectionEnvelope {d : ℕ} {β : ℝ} {scale : TorusScale} {P : PeriodicData d β scale}
    {μ : Measure (Configuration d)} (H : ErgodicData P μ) (hβ : 0 ≤ β) :
    let degree := (Fintype.card (Fin d × Bool) : ℝ)
    ∀ x, infiniteTwoPoint μ 0 x ≤ degree * β * P.C * latticeKernel x +
      (degree * β) ^ 2 * (P.C ^ 2 * (2 : ℝ) ^ ((d : ℝ) - 2)) *
        greenConvolution latticeKernel x := by
  obtain ⟨_, _, htau, hdouble⟩ := finiteConnections H hβ
  have hsingle a b := (htau a b).trans (P.tauBound (b - a))
  letI : IsProbabilityMeasure μ := H.probability
  let Q := fun (x u : Lattice d) (i : Fin d × Bool) =>
    μ.real (twoFinite 0 u (u + directedStep i) x)
  let D := (2 : ℝ) ^ ((d : ℝ) - 2)
  have hpair (x u : Lattice d) (i : Fin d × Bool) :
      Q x u i ≤ P.C ^ 2 * D * (latticeKernel u * latticeKernel (u - x)) := by
    have hleft : finiteTwoPoint μ 0 u ≤ P.C * latticeKernel u := by simpa using hsingle 0 u
    have hright : finiteTwoPoint μ x (u + directedStep i) ≤
        P.C * (D * latticeKernel (u - x)) := by
      apply (hsingle x _).trans
      apply mul_le_mul_of_nonneg_left _ P.CNonneg
      rw [add_sub_right_comm]
      exact latticeKernel_shift (by have := P.dimension; omega) _ _ (directedStep_norm_le_one i)
    calc
      Q x u i ≤ finiteTwoPoint μ 0 u * finiteTwoPoint μ x (u + directedStep i) :=
        hdouble 0 u (u + directedStep i) x
      _ ≤ (P.C * latticeKernel u) * (P.C * (D * latticeKernel (u - x))) :=
        mul_le_mul hleft hright measureReal_nonneg (mul_nonneg P.CNonneg (latticeKernel_nonneg u))
      _ = _ := by ring
  have hf (x : Lattice d) : finiteTwoPoint μ 0 x ≤ P.C * latticeKernel x := by
    simpa using hsingle 0 x
  have hs := latticeKernel_square_summable P.dimension
  apply cut_bound (meanPathVertices := finitePathVertexMean μ 0) Q hβ latticeKernel_nonneg
    hs hf (fun _ _ _ => measureReal_nonneg) hpair
  intro x hsum
  let cuts : ExactCutIdentities β μ :=
    ⟨H.wired.firstCutIdentity H.noTwoInfiniteSides 0, H.wired.secondCutIdentity 0⟩
  obtain ⟨h₁, h₂⟩ := cuts.real_bounds hβ (H.forest.mono fun _ h => h.1) x hsum
  exact ⟨h₁, h₂.le⟩

/-- Away from a finite exceptional set, two vertices have arbitrarily small
probability of belonging to the same infinite tree. -/
theorem infiniteConnectionSmall {d : ℕ} {β : ℝ} {scale : TorusScale} {P : PeriodicData d β scale}
    {μ : Measure (Configuration d)} (H : ErgodicData P μ) (hβ : 0 ≤ β) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset (Lattice d),
      ∀ x ∉ F, infiniteTwoPoint μ 0 x < ε :=
  sameTree_small_outside latticeKernel_nonneg (latticeKernel_square_summable P.dimension)
    (infiniteConnectionEnvelope H hβ)


private theorem exists_tree_labels {d k : ℕ} (ω : Configuration d)
    (hf : (infiniteTrees ω).Finite) (hk : (infiniteTrees ω).ncard = k) :
    ∃ label : Lattice d → Option (Fin k), ∀ a b,
      sameLabel label a b = (sameInfinite a b).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  letI : Finite (infiniteTrees ω) := hf
  let e : (infiniteTrees ω) ≃ Fin k :=
    Finite.equivFinOfCardEq ((Set.Nat.card_coe_set_eq _).trans hk)
  have hmem (a : Lattice d) : tree ω a ∈ infiniteTrees ω ↔ (tree ω a).Infinite := by
    constructor
    · rintro ⟨_, _, hi⟩
      exact hi
    · exact fun hi => ⟨a, rfl, hi⟩
  let label (a : Lattice d) : Option (Fin k) :=
    if h : tree ω a ∈ infiniteTrees ω then some (e ⟨tree ω a, h⟩) else none
  refine ⟨label, fun a b => ?_⟩
  have hevent : (∃ j, label a = some j ∧ label b = some j) ↔ ω ∈ sameInfinite a b := by
    constructor
    · rintro ⟨j, ha, hb⟩
      by_cases hma : tree ω a ∈ infiniteTrees ω
      · by_cases hmb : tree ω b ∈ infiniteTrees ω
        · simp [label, hma] at ha
          simp [label, hmb] at hb
          exact ⟨congrArg Subtype.val (e.injective (ha.trans hb.symm)), (hmem a).mp hma⟩
        · simp [label, hmb] at hb
      · simp [label, hma] at ha
    · rintro ⟨hab, hi⟩
      have hma := (hmem a).2 hi
      have hmb : tree ω b ∈ infiniteTrees ω := hab ▸ hma
      refine ⟨e ⟨tree ω a, hma⟩, by simp [label, hma], ?_⟩
      have heq : (⟨tree ω a, hma⟩ : infiniteTrees ω) = ⟨tree ω b, hmb⟩ :=
        Subtype.ext hab
      simp [label, hmb, heq]
  simp [sameLabel, hevent, Set.indicator_apply]

private theorem count_lower {d k : ℕ} (μ : Measure (Configuration d)) [IsProbabilityMeasure μ]
    (hk : ∀ᵐ ω ∂μ, (infiniteTrees ω).Finite ∧ (infiniteTrees ω).ncard = k)
    (hmeas : ∀ a b : Lattice d, MeasurableSet (sameInfinite a b))
    (hdensity : ∀ a, μ.real (percolatesAt a) = μ.real (percolatesAt (0 : Lattice d)))
    (box : Finset (Lattice d)) (hbox : box.Nonempty) :
    μ.real (percolatesAt (0 : Lattice d)) ^ 2 ≤
      (k : ℝ) * boxAverage box (infiniteTwoPoint μ) := by
  classical
  let Valid (ω : Configuration d) (label : Lattice d → Option (Fin k)) :=
    ∀ a b, sameLabel label a b = (sameInfinite a b).indicator (fun _ => (1 : ℝ)) ω
  let label (ω : Configuration d) : Lattice d → Option (Fin k) :=
    if h : ∃ label, Valid ω label then Classical.choose h else fun _ => none
  have heq (a b : Lattice d) :
      (fun ω => sameLabel (label ω) a b) =ᵐ[μ] (sameInfinite a b).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hk] with ω hω
    have h : ∃ label, Valid ω label := exists_tree_labels ω hω.1 hω.2
    simpa only [label, dif_pos h] using (Classical.choose_spec h) a b
  have hint (a b : Lattice d) : Integrable (fun ω => sameLabel (label ω) a b) μ :=
    (((integrable_const (1 : ℝ)).indicator (hmeas a b)).congr (heq a b).symm)
  have hSame (a b : Lattice d) :
      (∫ ω, sameLabel (label ω) a b ∂μ) = infiniteTwoPoint μ a b :=
    (integral_congr_ae (heq a b)).trans (integral_indicator_one (hmeas a b))
  have hDiag (a : Lattice d) : infiniteTwoPoint μ a a = μ.real (percolatesAt a) := by
    unfold infiniteTwoPoint
    congr 1
    ext ω
    simp [sameInfinite, percolatesAt]
  exact boxAverage_lower_of_labels μ box hbox label (infiniteTwoPoint μ) hint hSame
    (fun a => (hDiag a).trans (hdensity a))

/-- Positive density and small same-tree probabilities rule out a finite number
of infinite trees in an ergodic component. -/
theorem infinitelyMany_of_ergodicData {d : ℕ} (hd : 5 ≤ d) {β : ℝ} {scale : TorusScale}
    {P : PeriodicData d β scale} {μ : Measure (Configuration d)}
    (H : ErgodicData P μ) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂μ, (infiniteTrees ω).Infinite := by
  letI : IsProbabilityMeasure μ := H.probability
  rcases countCases_of_translationErgodic μ measurableSet_percolatesAt
    measurableSet_sameInfinite H.ergodic with h | ⟨k, hk⟩
  · exact h
  · exfalso
    have hdensity := (finiteConnections H hβ).1
    have hpos : 0 < μ.real (percolatesAt (0 : Lattice d)) := hdensity ▸ P.thetaPos
    have hkpos : 0 < k := by
      by_contra! h0
      have heq : k = 0 := Nat.eq_zero_of_le_zero h0
      apply positive_density_excludes_zero μ hpos
      filter_upwards [hk] with ω hω
      exact (Set.ncard_eq_zero hω.1).mp (hω.2.trans heq)
    have hdpos : 0 < d := by omega
    have hsmall := boxAveragesSmall (latticeBox d hdpos) (latticeBox_nonempty d hdpos)
      (infiniteTwoPoint μ) (infiniteTwoPoint_le_one μ)
      (fun (F : Finset (Lattice d)) a b => b - a ∈ F)
      (by
        intro ε hε
        obtain ⟨F, hF⟩ := infiniteConnectionSmall H hβ ε hε
        refine ⟨F, fun a b hab => ?_⟩
        rw [stationary_infiniteTwoPoint H.stationary (measurableSet_sameInfinite 0)]
        exact (hF _ hab).le)
      (latticeBox_nearFraction_lt d hdpos)
    exact finite_count_impossible hpos hkpos (fun n =>
      count_lower μ hk measurableSet_sameInfinite
        (stationary_percolation_density H.stationary (measurableSet_percolatesAt 0)) _
        (latticeBox_nonempty d hdpos n))
      hsmall

/-- A mixture of ergodic laws. The identity is stated for every measurable event.
The law and ergodic hypotheses may vary with the component index. -/
structure ErgodicMixture {d : ℕ} {β : ℝ} {scale : TorusScale} (P : PeriodicData d β scale)
    (μ : Measure (Configuration d)) (ι : Type*) [MeasurableSpace ι] where
  mixing : Measure ι
  probability : IsProbabilityMeasure mixing
  component : ι → Measure (Configuration d)
  ergodic : ∀ᵐ i ∂mixing, Nonempty (ErgodicData P (component i))
  measurableEvaluation : ∀ s, MeasurableSet s → Measurable (fun i => component i s)
  disintegrates : ∀ s, MeasurableSet s → μ s = ∫⁻ i, component i s ∂mixing

/-- The lattice conclusion for a stationary law with the given ergodic mixture.
Instantiating this theorem for the arboreal gas requires the bridges documented
in the project README. -/
theorem infinitelyMany_of_stationaryMixture {d : ℕ} (hd : 5 ≤ d) {β : ℝ} {scale : TorusScale}
    (hβ : 0 ≤ β) {P : PeriodicData d β scale} {μ : Measure (Configuration d)}
    {ι : Type*} [MeasurableSpace ι] (H : ErgodicMixture P μ ι) :
    ∀ᵐ ω ∂μ, (infiniteTrees ω).Infinite := by
  apply ae_iff.mpr
  change μ (infiniteTreeEvent d)ᶜ = 0
  rw [H.disintegrates _ (measurableSet_infiniteTreeEvent d).compl]
  have hZero : (fun i => H.component i (infiniteTreeEvent d)ᶜ) =ᵐ[H.mixing] fun _ => 0 := by
    filter_upwards [H.ergodic] with i hi
    obtain ⟨Hᵢ⟩ := hi
    exact ae_iff.mp (infinitelyMany_of_ergodicData hd Hᵢ hβ)
  rw [lintegral_congr_ae hZero, lintegral_zero]


/-- The origin has the same percolation density throughout the stationary mixture. -/
theorem density_of_stationaryMixture {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {P : PeriodicData d β scale} {μ : Measure (Configuration d)}
    {ι : Type*} [MeasurableSpace ι] (H : ErgodicMixture P μ ι) :
    μ.real (percolatesAt (0 : Lattice d)) = 1 - P.q := by
  letI : IsProbabilityMeasure H.mixing := H.probability
  let s := percolatesAt (0 : Lattice d)
  have hEq : (fun i => H.component i s) =ᵐ[H.mixing] fun _ => ENNReal.ofReal (1 - P.q) := by
    filter_upwards [H.ergodic] with i hi
    obtain ⟨Hᵢ⟩ := hi
    letI : IsProbabilityMeasure (H.component i) := Hᵢ.probability
    have hdensity := (finiteConnections Hᵢ hβ).1
    change H.component i s = ENNReal.ofReal (1 - P.q)
    rw [← hdensity]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  change (μ s).toReal = 1 - P.q
  rw [H.disintegrates s (measurableSet_percolatesAt 0), lintegral_congr_ae hEq,
    lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal P.thetaPos.le]

/-- Finite-pattern probabilities are independent of the choice of stationary
mixture, since all its ergodic components have the same periodic approximation. -/
theorem finitePatterns_of_stationaryMixture {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {P : PeriodicData d β scale} {μ : Measure (Configuration d)}
    {ι : Type*} [MeasurableSpace ι] (H : ErgodicMixture P μ ι) :
    IteratedApprox P.p (δ μ) := by
  letI : IsProbabilityMeasure H.mixing := H.probability
  obtain ⟨i₀, ⟨H₀⟩⟩ := H.ergodic.exists
  let μ₀ := H.component i₀
  letI : IsProbabilityMeasure μ₀ := H₀.probability
  have hbase := (finiteConnections H₀ hβ).2.1
  have heq : δ μ = δ μ₀ := by
    funext S
    let s := separatedFinite S
    have hEq : (fun i => H.component i s) =ᵐ[H.mixing] fun _ => μ₀ s := by
      filter_upwards [H.ergodic] with i hi
      obtain ⟨Hᵢ⟩ := hi
      letI : IsProbabilityMeasure (H.component i) := Hᵢ.probability
      have hpattern := eq_of_iteratedApprox (finiteConnections Hᵢ hβ).2.1 hbase
      have hReal : (H.component i s).toReal = (μ₀ s).toReal := congrFun hpattern S
      calc
        H.component i s = ENNReal.ofReal (H.component i s).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ = _ := by rw [hReal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change (μ s).toReal = (μ₀ s).toReal
    rw [H.disintegrates s (measurableSet_separatedFinite S),
      lintegral_congr_ae hEq, lintegral_const, measure_univ, mul_one]
  rw [heq]
  exact hbase


/-- Integrating a common probability over a mixture preserves that probability. -/
theorem ErgodicMixture.measureReal_eq_of_ae {d : ℕ} {β : ℝ} {scale : TorusScale} {P : PeriodicData d β scale}
    {μ : Measure (Configuration d)} {ι : Type*} [MeasurableSpace ι]
    (H : ErgodicMixture P μ ι) {s : Set (Configuration d)} (hs : MeasurableSet s)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ i ∂H.mixing, (H.component i).real s = c) :
    μ.real s = c := by
  letI : IsProbabilityMeasure H.mixing := H.probability
  have heq : (fun i => H.component i s) =ᵐ[H.mixing] fun _ => ENNReal.ofReal c := by
    filter_upwards [H.ergodic, h] with i hi hi'
    obtain ⟨Hi⟩ := hi
    letI : IsProbabilityMeasure (H.component i) := Hi.probability
    rw [← hi']
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  change (μ s).toReal = c
  rw [H.disintegrates _ hs, lintegral_congr_ae heq, lintegral_const, measure_univ,
    mul_one, ENNReal.toReal_ofReal hc]

/-- A uniform probability bound in the components remains valid in the mixture. -/
theorem ErgodicMixture.measureReal_le_of_ae {d : ℕ} {β : ℝ} {scale : TorusScale} {P : PeriodicData d β scale}
    {μ : Measure (Configuration d)} {ι : Type*} [MeasurableSpace ι]
    (H : ErgodicMixture P μ ι) {s : Set (Configuration d)} (hs : MeasurableSet s)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ i ∂H.mixing, (H.component i).real s ≤ c) :
    μ.real s ≤ c := by
  letI : IsProbabilityMeasure H.mixing := H.probability
  have hle : (fun i => H.component i s) ≤ᵐ[H.mixing] fun _ => ENNReal.ofReal c := by
    filter_upwards [H.ergodic, h] with i hi hi'
    obtain ⟨Hi⟩ := hi
    letI : IsProbabilityMeasure (H.component i) := Hi.probability
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hi')
  have hBound : μ s ≤ ENNReal.ofReal c := by
    rw [H.disintegrates _ hs]
    simpa using lintegral_mono_ae hle
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound)
    ENNReal.ofReal_ne_top).mpr hBound |>.trans_eq (ENNReal.toReal_ofReal hc)

/-- The path sum expression makes each finite connection probability common
to the components. This permits the two-connection product bound to pass to
a mixture without a claim about products of arbitrary mixtures. -/
theorem connectionBounds_of_stationaryMixture {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {P : PeriodicData d β scale} {μ : Measure (Configuration d)}
    {ι : Type*} [MeasurableSpace ι] (H : ErgodicMixture P μ ι) :
    (∀ a b, finiteTwoPoint μ a b ≤ P.tauLimit (b - a)) ∧
    (∀ a u v b, μ.real (twoFinite a u v b) ≤ finiteTwoPoint μ a u * finiteTwoPoint μ b v) ∧
    (∀ x u v, nearestNeighbour u v → 2 * ‖x‖ < ‖u‖ →
      μ.real (twoFinite 0 u v x) ≤
        P.C ^ 2 * (3 : ℝ) ^ ((d : ℝ) - 2) * (1 + ‖u‖) ^ (4 - 2 * (d : ℝ))) := by
  letI : IsProbabilityMeasure H.mixing := H.probability
  obtain ⟨i₀, ⟨H₀⟩⟩ := H.ergodic.exists
  let μ₀ := H.component i₀
  have h0 := finiteConnections H₀ hβ
  have hSame (a b : Lattice d) :
      ∀ᵐ i ∂H.mixing, finiteTwoPoint (H.component i) a b = finiteTwoPoint μ₀ a b := by
    filter_upwards [H.ergodic] with i hi
    obtain ⟨Hi⟩ := hi
    have hpatterns := eq_of_iteratedApprox (finiteConnections Hi hβ).2.1 h0.2.1
    rw [Hi.wired.finiteTwoPoint_latticePaths, H₀.wired.finiteTwoPoint_latticePaths, hpatterns]
  have hSingle (a b : Lattice d) : finiteTwoPoint μ a b = finiteTwoPoint μ₀ a b :=
    H.measureReal_eq_of_ae (measurableSet_sameFinite a b) measureReal_nonneg (hSame a b)
  refine ⟨fun a b => (hSingle a b).trans_le (h0.2.2.1 a b), ?_, ?_⟩
  · intro a u v b
    rw [hSingle a u, hSingle b v]
    apply H.measureReal_le_of_ae (measurableSet_twoFinite a u v b)
      (mul_nonneg measureReal_nonneg measureReal_nonneg)
    filter_upwards [H.ergodic, hSame a u, hSame b v] with i hi h₁ h₂
    obtain ⟨Hi⟩ := hi
    exact ((finiteConnections Hi hβ).2.2.2 a u v b).trans_eq (by rw [h₁, h₂]; rfl)
  · intro x u v hadj hfar
    apply H.measureReal_le_of_ae (measurableSet_twoFinite 0 u v x) (by positivity)
    filter_upwards [H.ergodic] with i hi
    obtain ⟨Hi⟩ := hi
    exact farTwoFinite Hi hβ x u v hadj hfar

/-- The same convolution bound holds for an arbitrary stationary mixture. -/
theorem infiniteConnectionEnvelope_of_stationaryMixture {d : ℕ} {β : ℝ} {scale : TorusScale} (hβ : 0 ≤ β)
    {P : PeriodicData d β scale} {μ : Measure (Configuration d)}
    {ι : Type*} [MeasurableSpace ι] (H : ErgodicMixture P μ ι) :
    let degree := (Fintype.card (Fin d × Bool) : ℝ)
    ∀ x, infiniteTwoPoint μ 0 x ≤ degree * β * P.C * latticeKernel x +
      (degree * β) ^ 2 * (P.C ^ 2 * (2 : ℝ) ^ ((d : ℝ) - 2)) *
        greenConvolution latticeKernel x := by
  intro degree x
  have hconv : 0 ≤ greenConvolution latticeKernel x :=
    tsum_nonneg (fun u => mul_nonneg (latticeKernel_nonneg u) (latticeKernel_nonneg (u - x)))
  have hC := P.CNonneg
  apply H.measureReal_le_of_ae (measurableSet_sameInfinite 0 x)
    (by have hg := latticeKernel_nonneg x; positivity)
  filter_upwards [H.ergodic] with i hi
  obtain ⟨Hi⟩ := hi
  exact infiniteConnectionEnvelope Hi hβ x


/-- The manuscript's power bound holds with one constant for all stationary
laws with the same torus data. -/
theorem uniformInfiniteConnectionPower {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {scale : TorusScale} {P : PeriodicData d β scale} {ι : Type*} [MeasurableSpace ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure (Configuration d), ErgodicMixture P μ ι →
      ∀ x, infiniteTwoPoint μ 0 x ≤ C * (1 + ‖x‖) ^ (4 - (d : ℝ)) := by
  obtain ⟨C, hC, hdecay⟩ := latticeKernel_convolution_le P.dimension
  let degree := (Fintype.card (Fin d × Bool) : ℝ)
  let A := degree * β * P.C
  let B := (degree * β) ^ 2 * (P.C ^ 2 * (2 : ℝ) ^ ((d : ℝ) - 2))
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ) P.CNonneg
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A + B * C, add_nonneg hA (mul_nonneg hB hC), fun μ H x => ?_⟩
  have hbase : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hkernel : latticeKernel x ≤ (1 + ‖x‖) ^ (4 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  calc
    infiniteTwoPoint μ 0 x ≤ A * latticeKernel x + B * greenConvolution latticeKernel x :=
      infiniteConnectionEnvelope_of_stationaryMixture hβ H x
    _ ≤ A * (1 + ‖x‖) ^ (4 - (d : ℝ)) +
        B * (C * (1 + ‖x‖) ^ (4 - (d : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hkernel hA)
        (mul_le_mul_of_nonneg_left (hdecay x) hB)
    _ = _ := by ring


/-- The stationary Gibbs decomposition supplied by the literature,
separated from the model-specific pressure, boundary, and cut obligations. -/
structure WiredErgodicDecomposition {d : ℕ} (β : ℝ)
    (μ : Measure (Configuration d)) (ι : Type*) [MeasurableSpace ι] where
  mixing : Measure ι
  probability : IsProbabilityMeasure mixing
  component : ι → Measure (Configuration d)
  componentLaws : ∀ᵐ i ∂mixing, IsWiredGibbs β (component i) ∧
    TranslationInvariantLaw (component i) ∧ TranslationErgodicLaw (component i)
  measurableEvaluation : ∀ s, MeasurableSet s → Measurable (fun i => component i s)
  disintegrates : ∀ s, MeasurableSet s → μ s = ∫⁻ i, component i s ∂mixing

theorem WiredErgodicDecomposition.toMixture {d : ℕ} {β : ℝ} {scale : TorusScale}
    {μ : Measure (Configuration d)} {ι : Type*} [MeasurableSpace ι]
    {P : PeriodicData d β scale} (H : WiredErgodicDecomposition β μ ι)
    (spatial : SpatialErgodicInput (d := d))
    (oneEnded : OneEndedInput (d := d))
    (bridge : ∀ ν, IsWiredGibbs β ν → TranslationInvariantLaw ν →
      TranslationErgodicLaw ν → Nonempty (ErgodicComparison P ν)) :
    Nonempty (ErgodicMixture P μ ι) := by
  refine ⟨⟨H.mixing, H.probability, H.component, ?_, H.measurableEvaluation, H.disintegrates⟩⟩
  filter_upwards [H.componentLaws] with i hi
  obtain ⟨B⟩ := bridge _ hi.1 hi.2.1 hi.2.2
  exact ⟨{ toErgodicComparison := B
           wired := hi.1
           stationary := hi.2.1
           ergodic := hi.2.2
           noTwoInfiniteSides := hi.1.ae_noTwoInfiniteSides (oneEnded _ _ hi.1 hi.2.1)
           spatial := spatial _ hi.1.2.1 hi.2.1 hi.2.2 }⟩

/-- The conditional high-dimensional conclusion for the actual wired Gibbs
specification and the actual marked tori at one fixed scale. The decomposition
and manuscript-specific bridges are separate inputs. -/
theorem highDimensionalArborealGas {d : ℕ} (hd : 5 ≤ d)
    {ι : Type*} [MeasurableSpace ι]
    (scale : TorusScale) (β₀ : ℝ) (hβ₀ : 0 ≤ β₀)
    (periodic : ∀ β > β₀, PeriodicData d β scale)
    (decomposes : ∀ β > β₀, ∀ μ : Measure (Configuration d), IsWiredGibbs β μ → TranslationInvariantLaw μ →
      Nonempty (WiredErgodicDecomposition β μ ι))
    (spatial : SpatialErgodicInput (d := d))
    (oneEnded : OneEndedInput (d := d))
    (bridge : ∀ β (hβ : β₀ < β) μ, IsWiredGibbs β μ →
      TranslationInvariantLaw μ → TranslationErgodicLaw μ →
      Nonempty (ErgodicComparison (periodic β hβ) μ)) :
    ∀ β (hβ : β₀ < β), ∃ C : ℝ, 0 ≤ C ∧
      ∀ μ, IsWiredGibbs β μ → TranslationInvariantLaw μ →
        (∀ᵐ ω ∂μ, (infiniteTrees ω).Infinite) ∧
        μ.real (percolatesAt (0 : Lattice d)) = 1 - (periodic β hβ).q ∧
        0 < 1 - (periodic β hβ).q ∧
        ∀ x, infiniteTwoPoint μ 0 x ≤ C * (1 + ‖x‖) ^ (4 - (d : ℝ)) := by
  intro β hβ
  have hβ' : 0 ≤ β := hβ₀.trans hβ.le
  obtain ⟨C, hC, hpower⟩ :=
    uniformInfiniteConnectionPower (ι := ι) (P := periodic β hβ) hβ'
  refine ⟨C, hC, fun μ hG hstat => ?_⟩
  obtain ⟨H⟩ := decomposes β hβ μ hG hstat
  obtain ⟨hmix⟩ := H.toMixture spatial oneEnded (bridge β hβ)
  exact ⟨infinitelyMany_of_stationaryMixture hd hβ' hmix, density_of_stationaryMixture hβ' hmix,
    (periodic β hβ).thetaPos, hpower μ hmix⟩

end ArborealGas
