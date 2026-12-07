import ArborealGas.CompactFieldWeights
import ArborealGas.DiffuseWindow
import ArborealGas.WiredMarkProbability

/-! Identify the actual conditional diffuse tilt with the compact-box field. -/

namespace ArborealGas

open scoped BigOperators ENNReal

private theorem sum_translatedKernel_as_weight_sum {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (Sym2 (Lattice d))) (f : Configuration d → ℝ)
    (a : Lattice d) (ω : Configuration d) :
    translatedResamplingMoment β E f a ω =
      (∑ B ∈ E.powerset, wiredWeight β E B ω *
        f (translateConfiguration a (replaceInterior E B ω))) / wiredPartition β E ω := by
  unfold translatedResamplingMoment
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro B hB
  rw [wiredLocalProbability, if_pos (Finset.mem_powerset.mp hB),
    ENNReal.toReal_ofReal (div_nonneg (wiredWeight_nonneg β hβ E B ω)
      (wiredPartition_pos β hβ E ω).le), div_mul_eq_mul_div]

/-- The conditional patterns computed from finite forests with compact
field agree exactly with the diffuse-field ratios used in the Gibbs
averaging argument. -/
theorem wiredFieldPattern_compact_eq_resampled {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (Sym2 (Lattice d))) (a : Lattice d) (m r : ℕ)
    (V S : Finset (Lattice d))
    (hV : (diffuseCube d r).image (fun i => a + i) ⊆ V)
    (hS : S.image (fun i => a + i) ⊆ V) (ω : Configuration d) :
    wiredFieldPattern β V (S.image (fun i => a + i)) E (compactSiteField a m r) ω =
      translatedResamplingMoment β E (diffusePatternWeight m r S) a ω /
        translatedResamplingMoment β E (diffuseWeight m r) a ω := by
  rw [sum_translatedKernel_as_weight_sum hβ, sum_translatedKernel_as_weight_sum hβ,
    div_div_div_cancel_right₀ (wiredPartition_pos β hβ E ω).ne']
  unfold wiredFieldPattern
  dsimp only
  congr 1
  · exact Finset.sum_congr rfl (fun B _ => by
      rw [compactFieldPatternWeight_eq_diffusePatternWeight a m r V S hV hS])
  · exact Finset.sum_congr rfl (fun B _ => by
      rw [compactFieldWeight_eq_diffuseWeight a m r V hV])

end ArborealGas
