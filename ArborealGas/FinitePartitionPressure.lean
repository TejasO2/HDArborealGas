import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Surface estimates by deletion of candidate edges

A finite family of feasible edge sets is hereditary when deleting an
occupied edge preserves feasibility. The bound is independent of the
edge labels and applies equally before and after boundary identification.
-/

namespace ArborealGas

open Finset

/-- Partition function of a hereditary family on the available labelled edges. -/
noncomputable def hereditaryPartition {E : Type*} (valid : Finset E → Prop)
    (edgeWeight : E → ℝ) (available : Finset E) : ℝ := by
  classical
  exact ∑ A ∈ available.powerset, if valid A then ∏ a ∈ A, edgeWeight a else 0

private theorem hereditaryTerm_nonneg {E : Type*} (valid : Finset E → Prop)
    [DecidablePred valid] (edgeWeight : E → ℝ) (hnonneg : ∀ e, 0 ≤ edgeWeight e)
    (A : Finset E) :
    0 ≤ if valid A then ∏ a ∈ A, edgeWeight a else 0 := by
  split_ifs
  · exact Finset.prod_nonneg fun a _ => hnonneg a
  · rfl

theorem hereditaryPartition_nonneg {E : Type*} (valid : Finset E → Prop)
    (edgeWeight : E → ℝ) (hnonneg : ∀ e, 0 ≤ edgeWeight e) (available : Finset E) :
    0 ≤ hereditaryPartition valid edgeWeight available := by
  classical
  exact Finset.sum_nonneg fun A _ => hereditaryTerm_nonneg valid edgeWeight hnonneg A

theorem hereditaryPartition_one_le {E : Type*} (valid : Finset E → Prop)
    (edgeWeight : E → ℝ) (hnonneg : ∀ e, 0 ≤ edgeWeight e) (available : Finset E)
    (hempty : valid ∅) : 1 ≤ hereditaryPartition valid edgeWeight available := by
  classical
  unfold hereditaryPartition
  simpa [hempty] using Finset.single_le_sum
    (f := fun A => if valid A then ∏ a ∈ A, edgeWeight a else 0)
    (fun A (_ : A ∈ available.powerset) => hereditaryTerm_nonneg valid edgeWeight hnonneg A)
    (Finset.empty_mem_powerset available)

theorem hereditaryPartition_mono {E : Type*} (valid : Finset E → Prop)
    (edgeWeight : E → ℝ) (hnonneg : ∀ e, 0 ≤ edgeWeight e)
    {A B : Finset E} (hAB : A ⊆ B) :
    hereditaryPartition valid edgeWeight A ≤ hereditaryPartition valid edgeWeight B := by
  classical
  unfold hereditaryPartition
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hAB) ?_
  exact fun a _ _ => hereditaryTerm_nonneg valid edgeWeight hnonneg a

/-- Adding a candidate edge of weight w multiplies the partition function by
at most 1 + w. Assign each configuration containing the edge to the one obtained
by deleting it. -/
theorem hereditaryPartition_insert_le {E : Type*} [DecidableEq E]
    (valid : Finset E → Prop) (edgeWeight : E → ℝ) (hnonneg : ∀ e, 0 ≤ edgeWeight e)
    (hvalid : ∀ ⦃A B⦄, A ⊆ B → valid B → valid A)
    (V : Finset E) {a : E} (ha : a ∉ V) :
    hereditaryPartition valid edgeWeight (insert a V) ≤
      (1 + edgeWeight a) * hereditaryPartition valid edgeWeight V := by
  classical
  have hd : Disjoint V.powerset (V.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro B hB hI
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hI
    exact ha (Finset.mem_powerset.mp hB (Finset.mem_insert_self a C))
  have hinj : Set.InjOn (insert a : Finset E → Finset E) ↑V.powerset := by
    intro B hB C hC heq
    have haB : a ∉ B := fun hm => ha (Finset.mem_powerset.mp hB hm)
    have haC : a ∉ C := fun hm => ha (Finset.mem_powerset.mp hC hm)
    simpa only [Finset.erase_insert haB, Finset.erase_insert haC] using congrArg
      (fun D : Finset E => D.erase a) heq
  unfold hereditaryPartition
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hinj,
    add_mul, one_mul, Finset.mul_sum]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro A hA
  by_cases hI : valid (insert a A)
  · have hAd := hvalid (Finset.subset_insert a A) hI
    have hAn : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
    simp only [hI, hAd, if_true, Finset.prod_insert hAn]
    exact le_rfl
  · simp only [hI, if_false]
    exact mul_nonneg (hnonneg a) (hereditaryTerm_nonneg valid edgeWeight hnonneg A)

/-- A finite family of boundary candidates costs at most the product of their
individual insertion factors. -/
theorem hereditaryPartition_union_le {E : Type*} [DecidableEq E]
    (valid : Finset E → Prop) (edgeWeight : E → ℝ) (hnonneg : ∀ e, 0 ≤ edgeWeight e)
    (hvalid : ∀ ⦃A B⦄, A ⊆ B → valid B → valid A)
    (V S : Finset E) :
    hereditaryPartition valid edgeWeight (S ∪ V) ≤
      (∏ a ∈ S, (1 + edgeWeight a)) * hereditaryPartition valid edgeWeight V := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.insert_union, Finset.prod_insert ha]
    by_cases haV : a ∈ S ∪ V
    · rw [Finset.insert_eq_of_mem haV, mul_assoc]
      exact ih.trans (le_mul_of_one_le_left
        (mul_nonneg (Finset.prod_nonneg fun e _ => by have := hnonneg e; positivity)
          (hereditaryPartition_nonneg valid edgeWeight hnonneg V))
        (le_add_of_nonneg_right (hnonneg a)))
    · exact (hereditaryPartition_insert_le valid edgeWeight hnonneg hvalid _ haV).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by have := hnonneg a; positivity))

/-- Taking logarithms yields the additive price of changing boundary candidates. -/
theorem log_hereditaryPartition_union_le {E : Type*} [DecidableEq E]
    (valid : Finset E → Prop) (edgeWeight : E → ℝ) (hnonneg : ∀ e, 0 ≤ edgeWeight e)
    (hvalid : ∀ ⦃A B⦄, A ⊆ B → valid B → valid A) (hempty : valid ∅)
    (V S : Finset E) :
    Real.log (hereditaryPartition valid edgeWeight (S ∪ V)) ≤
      Real.log (hereditaryPartition valid edgeWeight V) +
        ∑ a ∈ S, Real.log (1 + edgeWeight a) := by
  have hpos (e : E) : 0 < 1 + edgeWeight e := by have := hnonneg e; positivity
  have hP (W : Finset E) : 0 < hereditaryPartition valid edgeWeight W :=
    zero_lt_one.trans_le (hereditaryPartition_one_le valid edgeWeight hnonneg W hempty)
  have hlo := Real.log_le_log (hP _) (hereditaryPartition_union_le valid edgeWeight hnonneg hvalid V S)
  rw [Real.log_mul (Finset.prod_pos fun e _ => hpos e).ne' (hP V).ne'] at hlo
  rw [Real.log_prod S _ (fun e _ => (hpos e).ne')] at hlo
  simpa only [add_comm] using hlo


/-- On the boundary, a class of n identified labels contributes at most
the product for n unmerged singleton labels. -/
theorem boundaryGhostFactor_le {ι : Type*} (classes : Finset ι)
    (size : ι → ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (∏ C ∈ classes, (1 + h * (size C : ℝ))) ≤
      (1 + h) ^ (∑ C ∈ classes, size C) := by
  calc
    _ ≤ ∏ C ∈ classes, (1 + h) ^ size C :=
      Finset.prod_le_prod (fun C _ => add_nonneg zero_le_one (mul_nonneg hh (Nat.cast_nonneg _)))
        (fun C _ => by
          rw [mul_comm]
          exact one_add_mul_le_pow (show (-2 : ℝ) ≤ h by linarith only [hh]) _)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]

/-- The lower comparison uses the retained interior edges, and the upper
comparison charges the deleted candidates. -/
theorem log_hereditaryPartition_union_bounds {E : Type*} [DecidableEq E]
    (valid : Finset E → Prop) (edgeWeight : E → ℝ) (hnonneg : ∀ e, 0 ≤ edgeWeight e)
    (hvalid : ∀ ⦃A B⦄, A ⊆ B → valid B → valid A) (hempty : valid ∅)
    (V S : Finset E) :
    0 ≤ Real.log (hereditaryPartition valid edgeWeight (S ∪ V)) -
      Real.log (hereditaryPartition valid edgeWeight V) ∧
    Real.log (hereditaryPartition valid edgeWeight (S ∪ V)) -
      Real.log (hereditaryPartition valid edgeWeight V) ≤
        ∑ a ∈ S, Real.log (1 + edgeWeight a) := by
  constructor
  · refine sub_nonneg.mpr (Real.log_le_log ?_ ?_)
    · exact zero_lt_one.trans_le (hereditaryPartition_one_le valid edgeWeight hnonneg V hempty)
    · exact hereditaryPartition_mono valid edgeWeight hnonneg Finset.subset_union_right
  · exact sub_le_iff_le_add'.mpr
      (log_hereditaryPartition_union_le valid edgeWeight hnonneg hvalid hempty V S)

end ArborealGas
