import ArborealGas.FinitePartitionPressure
import ArborealGas.GibbsSpecification

/-!
# Deletion bounds for a fixed wired exterior

Keeping the exterior identification fixed, removing candidate edge labels
changes the log partition function by at most the total log insertion cost.
-/

namespace ArborealGas

open scoped BigOperators

/-- Deleting interior labels preserves all three wired-forest constraints. -/
theorem wiredAdmissible_mono {d : ℕ} {E B C : Finset (Sym2 (Lattice d))}
    {ω : Configuration d} (hBC : B ⊆ C) (hC : wiredAdmissible E C ω) :
    wiredAdmissible E B ω := by
  refine ⟨fun e he => hC.1 e (hBC he), hC.2.1.mono hBC, ?_⟩
  have hle := SimpleGraph.fromEdgeSet_mono (Set.image_mono
    (f := wiredEdgeImage E ω) (show (↑B : Set _) ⊆ ↑C from hBC))
  intro a p hp
  exact hC.2.2 (p.mapLe hle) (hp.mapLe hle)

/-- The fixed-exterior wired partition is the hereditary labelled-edge
partition with constant edge weight β. -/
theorem wiredPartition_eq_hereditaryPartition {d : ℕ} (β : ℝ)
    (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    wiredPartition β E ω = hereditaryPartition (fun B => wiredAdmissible E B ω) (fun _ => β) E := by
  classical
  simp only [wiredPartition, hereditaryPartition, wiredWeight, Finset.prod_const]

theorem log_wiredPartition_fixed_exterior_bounds {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (E S V : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    let Z := hereditaryPartition (fun B => wiredAdmissible E B ω) (fun _ => β)
    0 ≤ Real.log (Z (S ∪ V)) - Real.log (Z V) ∧
      Real.log (Z (S ∪ V)) - Real.log (Z V) ≤ (S.card : ℝ) * Real.log (1 + β) := by
  classical
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    log_hereditaryPartition_union_bounds (fun B => wiredAdmissible E B ω) (fun _ => β)
      (fun _ => hβ) (fun {_ _} hBC hC => wiredAdmissible_mono hBC hC)
      (wiredAdmissible_empty E ω) V S

end ArborealGas
