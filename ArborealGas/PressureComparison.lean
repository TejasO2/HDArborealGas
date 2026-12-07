import ArborealGas.BoundaryEdgeCounting
import ArborealGas.PressureSurface
import ArborealGas.RetainedPressureComparison
import ArborealGas.TorusPressureIdentity
import ArborealGas.WiredPressureDeletion

/-!
# Pressure comparison for a stationary wired Gibbs measure

Both pressure costs come from deleting candidates incident to the
boundary, once for the wired box and once for the periodic torus.
-/

namespace ArborealGas

open MeasureTheory
open scoped BigOperators Sym2

/-- Combine the fixed-exterior deletion estimate with a comparison of the
two retained partitions. -/
theorem IsWiredGibbs.box_pressure_comparison_of_core {d n : ℕ}
    {β h : ℝ} {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    (hstat : TranslationInvariantLaw μ) (scale : TorusScale) (hh : 0 < h)
    (hcore : ∀ ω : Configuration d, IsLatticeForest ω →
      let m := scale.side n
      let V := boxSites d m
      let E := boxEdges d m
      let R := boxCoreEdges d m
      (∑ B ∈ R.powerset, wiredWeight β E B ω *
        wiredFieldWeight V h (replaceInterior E B ω)) /
        (∑ B ∈ R.powerset, wiredWeight β E B ω) ≤
        (1 + β) ^ ((2 * d) * (boxBoundary d m).card) *
          (torusPartition scale d n β h / torusPartition scale d n β 0)) :
    rootTreePressure μ h ≤ periodicPressure (fun s => periodicPattern scale d β s n {0}) h +
      pressureSurfaceError scale d β h (2 * d + 2 * d) n := by
  classical
  let m := scale.side n
  let V := boxSites d m
  let E := boxEdges d m
  let R := boxCoreEdges d m
  let S := E \ R
  let N := (boxBoundary d m).card
  have hER : S ∪ R = E := Finset.sdiff_union_of_subset (boxCoreEdges_subset_boxEdges d m)
  have hE : ∀ e ∈ E, IsLatticeEdge e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl, (mem_boxEdges.mp he).2.2⟩
  have hS : S.card ≤ (2 * d) * N := card_boxEdges_sdiff_boxCoreEdges_le scale d n
  rw [periodicPressure_eq_log_torusPartition scale d n β hh]
  apply hG.rootTreePressure_le_torusLog_of_moment_bound hstat scale hh hE
  filter_upwards [hG.2.2.1] with ω hω
  have hp := wiredFieldMoment_le_retained hG.1.le hh.le V R S ω
  dsimp only at hp
  rw [hER, mul_div_assoc] at hp
  have hpos : 0 < 1 + β := by linarith only [hG.1]
  have hnonneg : 0 ≤ torusPartition scale d n β h / torusPartition scale d n β 0 :=
    div_nonneg (torusPartition_pos _ _ _ _ _).le (torusPartition_pos _ _ _ _ _).le
  refine hp.trans ((mul_le_mul_of_nonneg_left (hcore ω hω) (pow_nonneg hpos.le _)).trans ?_)
  rw [← mul_assoc, ← pow_add, Nat.add_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right hG.1.le) (Nat.add_le_add_right hS _)) hnonneg

/-- The normalized expected finite-tree contribution is at most the torus
pressure increment plus the vanishing boundary insertion cost. -/
theorem IsWiredGibbs.box_pressure_comparison {d n : ℕ}
    {β h : ℝ} {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    (hstat : TranslationInvariantLaw μ) (scale : TorusScale) (hh : 0 < h) :
    rootTreePressure μ h ≤ periodicPressure (fun s => periodicPattern scale d β s n {0}) h +
      pressureSurfaceError scale d β h (2 * d + 2 * d) n :=
  hG.box_pressure_comparison_of_core hstat scale hh
    (wiredRetainedRatio_le_torusPartition_ratio scale d n hG.1.le hh.le)

end ArborealGas
