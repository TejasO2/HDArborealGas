import ArborealGas.DiffuseLimit

/-!
# The diffuse-field test at arbitrary percolation density

At positive density the mass limit suppresses the infinite augmented class.
At zero density stationarity makes the event of hitting that class null
already at every fixed mass.
-/

namespace ArborealGas

open Filter MeasureTheory
open scoped Topology

/-- If the origin belongs to an infinite tree with probability zero, then
no designated site contributes an infinite-class term. -/
theorem diffuseInfiniteClassProbability_zero_of_stationary {d : ℕ}
    {μ : Measure (Configuration d)} [IsProbabilityMeasure μ]
    (hstat : TranslationInvariantLaw μ) (hzero : μ.real (percolatesAt 0) = 0)
    (S : Finset (Lattice d)) : diffuseInfiniteClassProbability μ S = 0 := by
  have hnull : μ (⋃ i : Lattice d, percolatesAt i) = 0 := by
    apply measure_iUnion_null
    intro i
    rw [← measureReal_eq_zero_iff, stationary_percolation_density hstat
      (measurableSet_percolatesAt 0) i]
    exact hzero
  rw [diffuseInfiniteClassProbability, measureReal_eq_zero_iff]
  refine measure_mono_null ?_ hnull
  rintro ω ⟨i, _, hi, _⟩
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- First grow the support at fixed total mass and then increase the mass.
The limiting pattern probabilities are those of distinct finite trees,
including in the case of zero percolation density. -/
theorem diffuseApprox_of_spatialErgodic {d : ℕ} (hd : 0 < d)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ]
    (hstat : TranslationInvariantLaw μ)
    (hSpatial : ∀ᵐ ω ∂μ, Tendsto (fun r => infiniteSiteFraction r ω) atTop
      (𝓝 (μ.real (percolatesAt 0)))) :
    DiffuseApprox (diffuseLocalProbability μ) (δ μ) := by
  have hlim := diffuseRadiusApprox_of_spatialErgodic hd μ hstat hSpatial
  rcases eq_or_lt_of_le (show 0 ≤ μ.real (percolatesAt 0) from measureReal_nonneg) with h | h
  · intro S ε hε
    refine ⟨0, fun m _ => ?_⟩
    have hz := diffuseInfiniteClassProbability_zero_of_stationary hstat h.symm S
    simpa only [hz, zero_div, add_zero] using hlim m S ε hε
  · have hθ : 0 < 1 - δ μ {0} := by
      rw [density_identity μ (measurableSet_percolatesAt 0), sub_sub_cancel]
      exact h
    exact diffuseApprox_of_normalizedLimit hθ hlim

end ArborealGas
