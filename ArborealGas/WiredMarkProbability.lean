import ArborealGas.BoundaryMarkLaw
import ArborealGas.ForcedMarkExpansion
import ArborealGas.WiredGhostForest

/-! Exact inclusion probabilities for physical site marks on the wired quotient. -/

namespace ArborealGas

open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem sum_powerset_disjSum {A B : Type*} (V : Finset A) (W : Finset B)
    (f : Finset (A ⊕ B) → ℝ) :
    (∑ D ∈ (V.disjSum W).powerset, f D) =
      ∑ C ∈ V.powerset, ∑ M ∈ W.powerset, f (C.disjSum M) := by
  classical
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1.disjSum p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr
      (Finset.disjSum_mono (Finset.mem_powerset.mp hp₁) (Finset.mem_powerset.mp hp₂))
  · intro a _ b _ h
    exact Prod.ext (Finset.disjSum_inj.mp h).1 (Finset.disjSum_inj.mp h).2
  · intro D hD
    have hsub := Finset.mem_powerset.mp hD
    exact ⟨(D.toLeft,D.toRight), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (by simpa using Finset.toLeft_subset_toLeft hsub),
        Finset.mem_powerset.mpr (by simpa using Finset.toRight_subset_toRight hsub)⟩,
      Finset.toLeft_disjSum_toRight⟩
  · intro p _
    rfl

/-- Bulk edges carry weight β, and a mark is weighted by its own site field. -/
def boxMarkEdgeWeight {d : ℕ} (β : ℝ) (t : Lattice d → ℝ) : BoxGhostLabel d → ℝ :=
  Sum.elim (fun _ => β) t

private theorem boxMarkEdgeWeight_product {d : ℕ} (β : ℝ) (t : Lattice d → ℝ)
    (B : Finset (Sym2 (Lattice d))) (M : Finset (Lattice d)) :
    (∏ e ∈ B.disjSum M, boxMarkEdgeWeight β t e) = β ^ B.card * ∏ a ∈ M, t a := by
  rw [← Finset.map_inl_disjUnion_map_inr, Finset.prod_disjUnion]
  simp [Finset.prod_map, boxMarkEdgeWeight]

private theorem boxGhostLabelWeight_eq {d : ℕ} (β : ℝ) (t : Lattice d → ℝ)
    (E B : Finset (Sym2 (Lattice d))) (ω : Configuration d) (M : Finset (Lattice d)) :
    labelledProductWeight
      (fun A => labelledForest (boxGhostEndpoint (wiredExteriorClass E ω)) (↑A : Set _))
      (boxMarkEdgeWeight β t) (B.disjSum M) =
      wiredWeight β E B ω * (if (↑M : Set (Lattice d)).InjOn
        (wiredAugmentedClass (replaceInterior E B ω)) then ∏ a ∈ M, t a else 0) := by
  classical
  unfold labelledProductWeight wiredWeight
  have h := labelledForest_wiredGhost_iff E B ω M
  by_cases ha : wiredAdmissible E B ω <;>
    by_cases hb : (↑M : Set (Lattice d)).InjOn (wiredAugmentedClass (replaceInterior E B ω)) <;>
    simp only [h, ha, hb, true_and, false_and, and_false, if_true, if_false,
      boxMarkEdgeWeight_product, mul_zero, zero_mul]

/-- The conditional probability of distinct unmarked augmented classes under
the given finite-volume field. -/
noncomputable def wiredFieldPattern {d : ℕ} (β : ℝ) (V U : Finset (Lattice d))
    (E : Finset (Sym2 (Lattice d))) (t : Lattice d → ℝ) (ω : Configuration d) : ℝ := by
  classical
  let cls B := wiredAugmentedClass (replaceInterior E B ω)
  exact (∑ B ∈ E.powerset, wiredWeight β E B ω *
          (if (↑U : Set (Lattice d)).InjOn (cls B) then
            weightedClassFieldWeight (remainingMarkSites V U (cls B)) (cls B) t else 0)) /
    (∑ B ∈ E.powerset, wiredWeight β E B ω * weightedClassFieldWeight V (cls B) t)

private theorem boxMarkObservation_contains {d m : ℕ} (U : Finset (BoxSite d m))
    (B : Finset (Sym2 (Lattice d))) (M : Finset (Lattice d)) :
    U ⊆ boxMarkObservation (B.disjSum M) ↔ U.image Subtype.val ⊆ M := by
  classical
  constructor
  · intro h a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    simpa [boxMarkObservation] using h hu
  · intro h a ha
    have hM := h (Finset.mem_image_of_mem Subtype.val ha)
    simpa [boxMarkObservation] using hM

/-- Reindex the mark-inclusion event by the bulk forest and optional marks.
Forcing a site mark removes its component factor and supplies its field weight. -/
theorem boxGhostMarkMass_contains_eq_wiredFieldPattern {d m : ℕ} (β : ℝ) (t : Lattice d → ℝ)
    (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) (U : Finset (BoxSite d m)) :
    markEventWeight (boxGhostMarkMass m (wiredExteriorClass E ω) E (boxMarkEdgeWeight β t))
      (fun A => U ⊆ A) =
        (∏ a ∈ U, t a.val) * wiredFieldPattern β (boxSites d m) (U.image Subtype.val) E t ω := by
  classical
  let V := boxSites d m
  let T := U.image Subtype.val
  have hTV : T ⊆ V := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    exact u.property
  let cls B := wiredAugmentedClass (replaceInterior E B ω)
  let w := boxMarkEdgeWeight β t
  have hp : (∏ a ∈ U, t a.val) = ∏ a ∈ T, t a :=
    (Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)).symm
  unfold boxGhostMarkMass
  rw [markEventWeight_weightedObservationMass]
  unfold finiteEventWeight boxGhostCandidates wiredFieldPattern
  rw [sum_powerset_disjSum, sum_powerset_disjSum, hp, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro B hB
    have hrewrite (M : Finset (Lattice d)) :
        (if U ⊆ boxMarkObservation (B.disjSum M) then
            labelledProductWeight
              (fun A => labelledForest (boxGhostEndpoint (wiredExteriorClass E ω)) ↑A)
              w (B.disjSum M) else 0) =
          wiredWeight β E B ω * (if T ⊆ M ∧ (↑M : Set (Lattice d)).InjOn (cls B)
            then ∏ a ∈ M, t a else 0) := by
      change (if U ⊆ boxMarkObservation _ then _ else _) = _
      rw [boxGhostLabelWeight_eq]
      simp only [boxMarkObservation_contains, cls, T]
      split_ifs <;> simp_all
    calc
      _ = ∑ M ∈ V.powerset, wiredWeight β E B ω *
          (if T ⊆ M ∧ (↑M : Set (Lattice d)).InjOn (cls B) then ∏ a ∈ M, t a else 0) :=
        Finset.sum_congr rfl (fun M _ => by
          by_cases hM : U ⊆ boxMarkObservation (B.disjSum M) <;>
            simpa only [Function.comp_apply, hM, if_true, if_false, w] using hrewrite M)
      _ = _ := by
        rw [← Finset.mul_sum, sum_distinct_weighted_marks_containing V T hTV (cls B) t]
        by_cases h : (↑T : Set (Lattice d)).InjOn (cls B)
        · simp only [T, cls, h, if_true]
          rw [mul_left_comm]
        · simp only [T, cls, h, if_false, mul_zero]
  · apply Finset.sum_congr rfl
    intro B hB
    simp_rw [boxGhostLabelWeight_eq]
    rw [← Finset.mul_sum, sum_distinct_weighted_marks_eq_weightedClassFieldWeight]

/-- The field partition before normalizing the wired pattern weight. -/
noncomputable def wiredFieldPartition {d : ℕ} (β : ℝ) (V : Finset (Lattice d))
    (E : Finset (Sym2 (Lattice d))) (t : Lattice d → ℝ) (ω : Configuration d) : ℝ :=
  ∑ B ∈ E.powerset, wiredWeight β E B ω *
    weightedClassFieldWeight V (wiredAugmentedClass (replaceInterior E B ω)) t

/-- The labelled marked partition function has exactly the weighted
component factors used by the resampled wired law. -/
theorem boxGhostPartition_eq_wiredFieldPartition {d m : ℕ} (β : ℝ) (t : Lattice d → ℝ)
    (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    hereditaryPartition
      (fun A => labelledForest (boxGhostEndpoint (wiredExteriorClass E ω)) (↑A : Set _))
      (boxMarkEdgeWeight β t) (boxGhostCandidates E m) =
    wiredFieldPartition β (boxSites d m) E t ω := by
  classical
  unfold hereditaryPartition boxGhostCandidates wiredFieldPartition
  rw [sum_powerset_disjSum]
  apply Finset.sum_congr rfl
  intro B _
  change (∑ M ∈ (boxSites d m).powerset, labelledProductWeight
    (fun A => labelledForest (boxGhostEndpoint (wiredExteriorClass E ω)) (↑A : Set _))
    (boxMarkEdgeWeight β t) (B.disjSum M)) = _
  simp_rw [boxGhostLabelWeight_eq]
  rw [← Finset.mul_sum, sum_distinct_weighted_marks_eq_weightedClassFieldWeight]

/-- The unnormalized pattern weight ignores the field at the test sites:
all components meeting a test site are required to carry no marks. -/
theorem wiredFieldPattern_mul_partition_congr {d m : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) (U : Finset (Lattice d))
    (t t' : Lattice d → ℝ) (ht : ∀ x, 0 ≤ t x) (ht' : ∀ x, 0 ≤ t' x)
    (h : ∀ x ∉ U, t x = t' x) :
    wiredFieldPattern β (boxSites d m) U E t ω * wiredFieldPartition β (boxSites d m) E t ω =
    wiredFieldPattern β (boxSites d m) U E t' ω * wiredFieldPartition β (boxSites d m) E t' ω := by
  classical
  have hz (r : Lattice d → ℝ) (hr : ∀ x, 0 ≤ r x) :
      wiredFieldPartition β (boxSites d m) E r ω ≠ 0 := by
    rw [← boxGhostPartition_eq_wiredFieldPartition]
    exact (boxGhostMarkMass_partition_pos (wiredExteriorClass E ω) E _ (fun l => by
      cases l with
      | inl e => exact hβ
      | inr a => exact hr a)).ne'
  unfold wiredFieldPattern
  dsimp only
  rw [show (∑ B ∈ E.powerset, wiredWeight β E B ω *
      weightedClassFieldWeight (boxSites d m) (wiredAugmentedClass (replaceInterior E B ω)) t) =
      wiredFieldPartition β (boxSites d m) E t ω from rfl,
    show (∑ B ∈ E.powerset, wiredWeight β E B ω *
      weightedClassFieldWeight (boxSites d m) (wiredAugmentedClass (replaceInterior E B ω)) t') =
      wiredFieldPartition β (boxSites d m) E t' ω from rfl,
    div_mul_cancel₀ _ (hz t ht), div_mul_cancel₀ _ (hz t' ht')]
  apply Finset.sum_congr rfl
  intro B _
  let cls := wiredAugmentedClass (replaceInterior E B ω)
  have he : weightedClassFieldWeight (remainingMarkSites (boxSites d m) U cls) cls t =
      weightedClassFieldWeight (remainingMarkSites (boxSites d m) U cls) cls t' := by
    unfold weightedClassFieldWeight
    apply Finset.prod_congr rfl
    intro c _
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    apply h a
    intro haU
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 (Finset.mem_image_of_mem _ haU)
  by_cases hB : (↑U : Set (Lattice d)).InjOn cls <;> simp [cls, hB, he]

end ArborealGas
