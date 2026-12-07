import ArborealGas.BoundarySpatialEstimate
import ArborealGas.BoundaryStability
import ArborealGas.BoundaryTorusLaw
import ArborealGas.DiffuseWindow
import ArborealGas.WiredFieldPatternProperties

/-! # Uniform constant-field boundary transfer in the common translation window -/

namespace ArborealGas

open Filter MeasureTheory
open scoped BigOperators Topology

/-- This radius covers both the diffuse field and the largest test pattern. -/
noncomputable def diffuseWindowRadius {d : ℕ} (r : ℕ) (S : Finset (Lattice d)) : ℕ :=
  Nat.find (exists_radius_superset (diffuseCube d r ∪ S))

theorem diffuseWindowRadius_subset {d : ℕ} (r : ℕ) (S : Finset (Lattice d)) :
    diffuseCube d r ∪ S ⊆ integerBox d (- (diffuseWindowRadius r S : ℤ)) (diffuseWindowRadius r S) :=
  Nat.find_spec (exists_radius_superset (diffuseCube d r ∪ S))

theorem translatedPattern_subset_diffuse_window {d side r : ℕ} {S U : Finset (Lattice d)}
    (hU : U ⊆ S) {a : Lattice d}
    (ha : a ∈ trimmedBox d side (diffuseWindowRadius r S)) :
    translatedPattern a U ⊆ boxInterior d side :=
  translatedPattern_subset_boxInterior ha (hU.trans (Finset.subset_union_right.trans
    (diffuseWindowRadius_subset r S)))

theorem translatedFieldSupport_subset_diffuse_window {d side r : ℕ} {S : Finset (Lattice d)}
    {a : Lattice d} (ha : a ∈ trimmedBox d side (diffuseWindowRadius r S)) :
    translatedPattern a (diffuseCube d r) ⊆ boxInterior d side :=
  translatedPattern_subset_boxInterior ha (Finset.subset_union_left.trans (diffuseWindowRadius_subset r S))

theorem markEventWeight_boxGhostMarkMass_wired_translate {d m : ℕ} {β h : ℝ}
    (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) (a : Lattice d) (U : Finset (Lattice d))
    (hU : translatedPattern a U ⊆ boxSites d m) :
    markEventWeight (boxGhostMarkMass m (wiredExteriorClass E ω) E (boxGhostConstantWeight β h))
      (fun M => translatedPattern a U ⊆ boxMarkSites M) =
        h ^ U.card * wiredFieldPattern β (boxSites d m) (translatedPattern a U) E (fun _ => h) ω := by
  let T := translatedPattern a U
  let X := boxLiftPattern T hU
  have hX : boxMarkSites X = T := by
    unfold boxMarkSites
    rw [Finset.map_eq_image]
    exact boxLiftPattern_image T hU
  have hE : (fun M : Finset (BoxSite d m) => T ⊆ boxMarkSites M) = (fun M => X ⊆ M) := by
    funext M
    apply propext
    rw [← hX]
    exact Finset.map_subset_map
  change markEventWeight _ (fun M => T ⊆ boxMarkSites M) = _
  rw [hE]
  simpa [T, X, boxGhostConstantWeight, boxMarkEdgeWeight] using
    boxGhostMarkMass_contains_eq_wiredFieldPattern β (fun _ => h) E ω X

/-- The fixed-field boundary error before dividing by the number of shifts. -/
theorem wiredFieldPattern_spatial_error (cover : StrongRayleighStochasticCovering)
    (star : WeightedForestStarStability) (scale : TorusScale) {d : ℕ} (n : ℕ)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) {ω : Configuration d} (hω : IsLatticeForest ω)
    (J U : Finset (Lattice d)) (hJ : ∀ a ∈ J, translatedPattern a U ⊆ boxInterior d (scale.side n)) :
    let side := scale.side n
    let E := boxEdges d side
    let q := fun a => wiredFieldPattern β (boxSites d side) (translatedPattern a U) E (fun _ => h) ω
    (∑ a ∈ J, |q a - periodicPattern scale d β h n U|) ≤
      ((U.card : ℝ) * 2 / h ^ U.card) * (boxBoundary d side).card := by
  classical
  dsimp only
  let side := scale.side n
  let E := boxEdges d side
  let c := wiredExteriorClass E ω
  let w : BoxGhostLabel d → ℝ := boxGhostConstantWeight β h
  have hw (e : BoxGhostLabel d) : 0 < w e := by
    cases e
    · exact hβ
    · exact hh
  have hstable := boxGhostMarkMass_stronglyRayleigh (m := side) star c E
    (fun _ he _ ha => boxEdges_endpoints_in_boxSites he ha) w (fun e _ => hw e)
  have hstable' := boxGhostMarkMass_torus_stronglyRayleigh scale (d := d) (n := n) hβ hh star
  obtain ⟨π⟩ := wiredTorusBoundaryMarkCoupling cover scale n hω w hw hstable hstable'
  have hb := fixedFieldBoundarySpatialEstimate _ _
    (boxGhostMarkMass_sum c E w (fun e => (hw e).le))
    (boxGhostMarkMass_sum id (torusBoxEdges scale d n) w (fun e => (hw e).le))
    π J U hJ hh
    (fun a => wiredFieldPattern β (boxSites d side) (translatedPattern a U) E (fun _ => h) ω)
    (fun _ => periodicPattern scale d β h n U)
    (fun a ha => markEventWeight_boxGhostMarkMass_wired_translate E ω a U
      ((hJ a ha).trans (boxInterior_subset_boxSites d side)))
    (fun a ha => markEventWeight_boxGhostMarkMass_torus_translate scale hβ.le hh a U
      ((hJ a ha).trans (boxInterior_subset_boxSites d side)))
  refine hb.trans_eq ?_
  push_cast
  ring

/-- The fixed-field quotient probabilities averaged with the same diffuse
tilt and translation window as the diffuse field observables. -/
noncomputable def diffuseBoundaryAverage {d : ℕ} (scale : TorusScale) (β : ℝ)
    (μ : Measure (Configuration d)) (h : ℝ) (m r n : ℕ) (S U : Finset (Lattice d)) : ℝ :=
  let side := scale.side n
  let E := boxEdges d side
  weightedBoundaryAverage μ (trimmedBox d side (diffuseWindowRadius r S))
    (translatedResamplingMoment β E (diffuseWeight m r))
    (fun a => wiredFieldPattern β (boxSites d side) (translatedPattern a U) E (fun _ => h))

/-- The weighted quotient probability converges to the corresponding torus
probability along the common window, uniformly over wired exteriors. -/
theorem diffuseBoundaryAverage_error (cover : StrongRayleighStochasticCovering)
    (star : WeightedForestStarStability) (scale : TorusScale) {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ] (hμ : ∀ᵐ ω ∂μ, IsLatticeForest ω)
    {h : ℝ} (hh : 0 < h) (m r : ℕ) (S U : Finset (Lattice d)) (hU : U ⊆ S) :
    Tendsto (fun n => diffuseBoundaryAverage scale β μ h m r n S U -
      periodicPattern scale d β h n U) atTop (𝓝 0) := by
  let R := diffuseWindowRadius r S
  let M := Real.exp m
  let K := (U.card : ℝ) * 2 / h ^ U.card
  let E n := boxEdges d (scale.side n)
  let W n := translatedResamplingMoment β (E n) (diffuseWeight m r)
  let q n a := wiredFieldPattern β (boxSites d (scale.side n)) (translatedPattern a U) (E n) (fun _ => h)
  have htrans n a (ha : a ∈ trimmedBox d (scale.side n) R) :
      translatedPattern a U ⊆ boxInterior d (scale.side n) :=
    translatedPattern_subset_diffuse_window hU ha
  change Tendsto (fun n => weightedBoundaryAverage μ (trimmedBox d (scale.side n) R) (W n) (q n) -
    periodicPattern scale d β h n U) atTop (𝓝 0)
  refine weightedBoundaryAverage_error_tendsto_zero μ scale.side (torusScale_side_tendsto_atTop scale)
    W q (fun n => periodicPattern scale d β h n U) M K (Real.exp_pos _).le (by positivity) ?_ ?_ ?_ ?_ ?_
  · intro n a _
    exact measurable_translatedResamplingMoment β (E n) (measurable_diffuseWeight m r) a
  · intro n a ha
    exact measurable_wiredFieldPattern_constant β hh (E n) (translatedPattern a U)
      ((htrans n a ha).trans (boxInterior_subset_boxSites d (scale.side n)))
  · intro n
    filter_upwards with ω
    intro a _
    exact translatedResamplingMoment_bounds hβ.le (E n) (diffuseWeight m r)
      (fun ξ => ⟨diffuseWeight_nonneg m r ξ, diffuseWeight_le_exp m r ξ⟩) a ω
  · intro n
    filter_upwards with ω
    intro a _
    exact wiredFieldPattern_range hβ.le _ _ _ _ (fun _ => hh.le) ω
  · intro n
    filter_upwards [hμ] with ω hω
    exact wiredFieldPattern_spatial_error cover star scale n hβ hh hω _ _ (htrans n)

theorem diffuseBoundaryAverage_eventual_error (cover : StrongRayleighStochasticCovering)
    (star : WeightedForestStarStability) (scale : TorusScale) {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ] (hμ : ∀ᵐ ω ∂μ, IsLatticeForest ω)
    {h : ℝ} (hh : 0 < h) (m r : ℕ) (S U : Finset (Lattice d)) (hU : U ⊆ S)
    {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N,
      |diffuseBoundaryAverage scale β μ h m r n S U - periodicPattern scale d β h n U| < ε := by
  have ht := diffuseBoundaryAverage_error cover star scale hβ μ hμ hh m r S U hU
  have h := Metric.tendsto_nhds.mp ht ε hε
  exact eventually_atTop.mp (by simpa only [Real.dist_eq, sub_zero] using h)

end ArborealGas
