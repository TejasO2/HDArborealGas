import ArborealGas.AllBetaComparison
import ArborealGas.AllBetaPressure
import ArborealGas.DiffuseAllBeta
import ArborealGas.TorusMonotonicity
import ArborealGas.Uniqueness

/-!
# Uniqueness of the translation-invariant Gibbs edge law at every positive β

The periodic approximants are the actual finite marked tori. A one-sided
pressure estimate suffices to compare them with the probabilities of
distinct finite trees. There is no input about existence of fixed-field
infinite-volume limits, the percolation density, or ends of infinite trees.
-/

namespace ArborealGas

open MeasureTheory
open scoped ENNReal

/-- The singleton lower bound holds for any stationary Gibbs law before
ergodic decomposition. A single volume threshold works for all sufficiently
small positive fields. -/
theorem IsWiredGibbs.periodic_singleton_lower {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ) (hstat : TranslationInvariantLaw μ)
    (scale : TorusScale) (star : WeightedForestStarStability)
    (negative : StrongRayleighNegativeAssociation) :
    ∀ ε > 0, ∃ η > 0, ∃ N, ∀ h, 0 < h → h < η → ∀ n ≥ N,
      δ μ {0} - ε ≤ periodicPattern scale d β h n {0} := by
  letI : IsProbabilityMeasure μ := hG.2.1
  exact rootDensity_le_periodic_eventually μ
    (fun n h => periodicPattern scale d β h n {0})
    (fun n => measurable_periodicPattern scale d β n {0})
    (fun n s _ => periodicPattern_range scale d β s n {0})
    (fun n _ _ hh hs => periodicPattern_singleton_antitone star negative scale d n hG.1 hh hs)
    (fun h => pressureSurfaceError scale d β h (2 * d + 2 * d))
    (fun h _ => pressureSurfaceError_tendsto_zero scale d β h (2 * d + 2 * d))
    (fun h hh n => hG.box_pressure_comparison (n := n) hstat scale hh)

/-- An ergodic law has the periodic approximation for every finite test.
The pressure comparison bounds the periodic singleton from below. The
diffuse comparison controls the joint error by the singleton deficits. -/
theorem finitePatterns_of_ergodic_allBeta {d : ℕ} (hd : 0 < d) {β : ℝ}
    (scale : TorusScale) (star : WeightedForestStarStability)
    (negative : StrongRayleighNegativeAssociation) (covering : StrongRayleighStochasticCovering)
    (spatial : SpatialErgodicInput (d := d)) {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (hstat : TranslationInvariantLaw μ) (herg : TranslationErgodicLaw μ) :
    IteratedApprox (periodicPattern scale d β) (δ μ) := by
  letI : IsProbabilityMeasure μ := hG.2.1
  have hweighted := hG.diffuseBoundaryComparison_eventual_of_pointwise hd hstat scale (by
    intro side ω hω t h ht hh T hT
    have hc := wiredFieldPattern_compact_comparison (m := side) star negative ω hω hG.1
      t (fun a => h - t a) ht (fun a _ => sub_pos.mpr (hh a)) T hT
    have hfield : (fun a => t a + (h - t a)) = (fun _ => h) := by
      funext a
      ring
    dsimp only at hc ⊢
    simp only [hfield] at hc
    exact ⟨sub_nonneg.mp hc.1, (sub_le_iff_le_add.mp hc.2).trans_eq (add_comm _ _)⟩)
  exact iteratedApprox_of_singletonLower (p := periodicPattern scale d β) (0 : Lattice d)
    diffuseComparisonConstant diffuseComparisonConstant_nonneg hweighted
    (fun h hh m r S U hU ε hε =>
      diffuseBoundaryAverage_eventual_error covering star scale hG.1 μ hG.2.2.1 hh m r S U hU hε)
    (stationary_finite_density hstat (measurableSet_percolatesAt 0))
    (diffuseApprox_of_spatialErgodic hd μ hstat (spatial μ hG.2.1 hstat herg))
    (periodicPattern_singleton scale d β) (by
      intro ε hε
      obtain ⟨η, hη, N, hN⟩ := hG.periodic_singleton_lower hstat scale star negative ε hε
      exact ⟨η, hη, fun h hh hlt => ⟨N, hN h hh hlt⟩⟩)

/-- Almost every component has the same finite-pattern probabilities.
Integrating those constants avoids any need for a volume threshold
uniform over the components of the decomposition. -/
theorem finitePatterns_of_stationary_allBeta {d : ℕ} (hd : 0 < d) {β : ℝ}
    (scale : TorusScale) (star : WeightedForestStarStability)
    (negative : StrongRayleighNegativeAssociation) (covering : StrongRayleighStochasticCovering)
    (spatial : SpatialErgodicInput (d := d)) {μ : Measure (Configuration d)}
    {ι : Type*} [MeasurableSpace ι] (H : WiredErgodicDecomposition β μ ι) :
    IteratedApprox (periodicPattern scale d β) (δ μ) := by
  letI : IsProbabilityMeasure H.mixing := H.probability
  obtain ⟨i₀, H₀⟩ := H.componentLaws.exists
  let μ₀ := H.component i₀
  letI : IsProbabilityMeasure μ₀ := H₀.1.2.1
  have hbase := finitePatterns_of_ergodic_allBeta hd scale star negative covering spatial
    H₀.1 H₀.2.1 H₀.2.2
  have heq : δ μ = δ μ₀ := by
    funext S
    let s := separatedFinite S
    have hEq : (fun i => H.component i s) =ᵐ[H.mixing] fun _ => μ₀ s := by
      filter_upwards [H.componentLaws] with i hi
      letI : IsProbabilityMeasure (H.component i) := hi.1.2.1
      have hpattern := eq_of_iteratedApprox
        (finitePatterns_of_ergodic_allBeta hd scale star negative covering spatial
          hi.1 hi.2.1 hi.2.2) hbase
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

/-- At most one stationary wired Gibbs edge law in each positive dimension
at every positive finite β. This part does not use an existence input. -/
theorem arborealGas_atMostOneGibbsLaw {d : ℕ} (hd : 0 < d)
    {ι : Type*} [MeasurableSpace ι]
    (star : WeightedForestStarStability) (negative : StrongRayleighNegativeAssociation)
    (covering : StrongRayleighStochasticCovering)
    (decomposes : ∀ β > 0, ∀ μ : Measure (Configuration d), IsWiredGibbs β μ →
      TranslationInvariantLaw μ → Nonempty (WiredErgodicDecomposition β μ ι))
    (spatial : SpatialErgodicInput (d := d)) (resampling : WiredUSFResampling d) :
    ∀ β > 0, ∀ μ ν : Measure (Configuration d),
      IsWiredGibbs β μ → TranslationInvariantLaw μ →
        IsWiredGibbs β ν → TranslationInvariantLaw ν → μ = ν := by
  intro β hβ μ ν hμ hμstat hν hνstat
  obtain ⟨Dμ⟩ := decomposes β hβ μ hμ hμstat
  obtain ⟨Dν⟩ := decomposes β hβ ν hν hνstat
  -- Any common scale works. Use tori of side 3^(n+1).
  let scale : TorusScale := ⟨3, le_rfl⟩
  have hδ : δ μ = δ ν := eq_of_iteratedApprox
    (finitePatterns_of_stationary_allBeta hd scale star negative covering spatial Dμ)
    (finitePatterns_of_stationary_allBeta hd scale star negative covering spatial Dν)
  exact wiredGibbsEdgeLaw_eq_of_delta_eq resampling hμ hμstat hν hνstat hδ

/-- Existence and uniqueness on the occupied edges. The additional input
is stationary existence from torus subsequential limits and the wired
representation of Halberstam–Hutchcroft (Proposition 2.1, Corollary 3.8). -/
theorem arborealGas_uniqueGibbsLaw {d : ℕ} (hd : 0 < d)
    {ι : Type*} [MeasurableSpace ι]
    (star : WeightedForestStarStability) (negative : StrongRayleighNegativeAssociation)
    (covering : StrongRayleighStochasticCovering)
    (decomposes : ∀ β > 0, ∀ μ : Measure (Configuration d), IsWiredGibbs β μ →
      TranslationInvariantLaw μ → Nonempty (WiredErgodicDecomposition β μ ι))
    (spatial : SpatialErgodicInput (d := d)) (resampling : WiredUSFResampling d)
    (existence : ∀ β > 0, ∃ μ : Measure (Configuration d),
      IsWiredGibbs β μ ∧ TranslationInvariantLaw μ) :
    ∀ β > 0, ∃! μ : Measure (Configuration d),
      IsWiredGibbs β μ ∧ TranslationInvariantLaw μ := by
  intro β hβ
  obtain ⟨μ, hμ, hμstat⟩ := existence β hβ
  refine ⟨μ, ⟨hμ, hμstat⟩, ?_⟩
  rintro ν ⟨hν, hνstat⟩
  exact arborealGas_atMostOneGibbsLaw hd star negative covering decomposes spatial resampling
    β hβ ν μ hν hνstat hμ hμstat

end ArborealGas
