import ArborealGas.FiniteFieldWeight
import Mathlib.Data.Finset.Powerset

/-!
# The expansion of the mark partition function

Choosing at most one marked site in each class gives each class a
factor of one plus the field times the size of that class.
-/

namespace ArborealGas

open Finset Set

private noncomputable def markSubsetWeight {A X : Type*} [DecidableEq A] [DecidableEq X]
    (cls : A → X) (h : ℝ) (M : Finset A) : ℝ :=
  if (↑M : Set A).InjOn cls then h ^ M.card else 0

private noncomputable def markSubsetPartition {A X : Type*} [DecidableEq A] [DecidableEq X]
    (V : Finset A) (cls : A → X) (h : ℝ) : ℝ :=
  ∑ M ∈ V.powerset, markSubsetWeight cls h M

private theorem classFieldWeight_factor {A X : Type*} [DecidableEq X]
    (V : Finset A) (cls : A → X) (x : X) (h : ℝ) :
    classFieldWeight V cls h =
      (1 + h * ((V.filter (fun a => cls a = x)).card : ℝ)) *
        classFieldWeight (V.filter (fun a => cls a ≠ x)) cls h := by
  classical
  let f (y : X) := 1 + h * ((V.filter (fun a => cls a = y)).card : ℝ)
  have he : (V.filter (fun a => cls a ≠ x)).image cls = (V.image cls).erase x := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨a, ⟨ha, hax⟩, rfl⟩
      exact ⟨hax, ⟨a, ha, rfl⟩⟩
    · rintro ⟨hyx, a, ha, rfl⟩
      exact ⟨a, ⟨ha, hyx⟩, rfl⟩
  have hr : classFieldWeight (V.filter (fun a => cls a ≠ x)) cls h =
      ∏ y ∈ (V.image cls).erase x, f y := by
    unfold classFieldWeight
    refine Finset.prod_congr he fun y hy => ?_
    have hyx := (Finset.mem_erase.mp hy).1
    have hf : (V.filter (fun a => cls a ≠ x)).filter (fun a => cls a = y) =
        V.filter (fun a => cls a = y) := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨ha,_⟩,he⟩ => ⟨ha,he⟩,
        fun ⟨ha,he⟩ => ⟨⟨ha, he ▸ hyx⟩,he⟩⟩
    rw [hf]
  rw [hr]
  change (∏ y ∈ V.image cls, f y) = f x * _
  by_cases hx : x ∈ V.image cls
  · exact (Finset.mul_prod_erase (V.image cls) f hx).symm
  · have hf : V.filter (fun a => cls a = x) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨ha', hax⟩ := Finset.mem_filter.mp ha
      exact hx (Finset.mem_image.mpr ⟨a, ha', hax⟩)
    simp only [Finset.erase_eq_of_not_mem hx, f, hf, Finset.card_empty, Nat.cast_zero,
      mul_zero, add_zero, one_mul]

private theorem markSubsetPartition_insert {A X : Type*} [DecidableEq A] [DecidableEq X]
    (V : Finset A) (cls : A → X) (h : ℝ) {a : A} (ha : a ∉ V) :
    markSubsetPartition (insert a V) cls h = markSubsetPartition V cls h +
      h * markSubsetPartition (V.filter (fun b => cls b ≠ cls a)) cls h := by
  classical
  let W := V.filter (fun b => cls b ≠ cls a)
  have hN {M : Finset A} (hM : M ∈ V.powerset) : a ∉ M :=
    fun hm => ha (Finset.mem_powerset.mp hM hm)
  have hd : Disjoint V.powerset (V.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro B hB hI
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hI
    exact hN hB (Finset.mem_insert_self a C)
  have hi : (↑V.powerset : Set (Finset A)).InjOn (insert a) := by
    intro B hB C hC he
    simpa only [Finset.erase_insert (hN hB), Finset.erase_insert (hN hC)] using
      congrArg (fun D : Finset A => D.erase a) he
  have hterm {M : Finset A} (hM : M ∈ V.powerset) :
      markSubsetWeight cls h (insert a M) =
        if M ⊆ W then h * markSubsetWeight cls h M else 0 := by
    have hf : cls a ∉ cls '' (↑M : Set A) ↔ M ⊆ W := by
      constructor
      · intro hn b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hM hb,
          fun he => hn ⟨b, hb, he⟩⟩
      · rintro ht ⟨b, hb, he⟩
        exact (Finset.mem_filter.mp (ht hb)).2 he
    have hi' : (↑(insert a M) : Set A).InjOn cls ↔ (↑M : Set A).InjOn cls ∧ M ⊆ W := by
      rw [Finset.coe_insert, Set.injOn_insert (show a ∉ (↑M : Set A) from hN hM), hf]
    unfold markSubsetWeight
    by_cases hs : M ⊆ W <;> by_cases hj : (↑M : Set A).InjOn cls <;>
      simp only [hi', hs, hj, and_true, and_false, true_and, false_and, if_true, if_false,
        mul_zero, Finset.card_insert_of_not_mem (hN hM), pow_succ']
  have hp : V.powerset.filter (fun M => M ⊆ W) = W.powerset := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact and_iff_right_of_imp (fun hm => hm.trans (Finset.filter_subset _ _))
  unfold markSubsetPartition
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hi]
  apply congrArg (fun x => (∑ M ∈ V.powerset, markSubsetWeight cls h M) + x)
  calc
    _ = ∑ M ∈ V.powerset, if M ⊆ W then h * markSubsetWeight cls h M else 0 :=
      Finset.sum_congr rfl fun M hM => hterm hM
    _ = _ := by
      rw [← Finset.sum_filter, hp, Finset.mul_sum]

private theorem markSubsetPartition_eq_classFieldWeight {A X : Type*}
    [DecidableEq A] [DecidableEq X] (V : Finset A) (cls : A → X) (h : ℝ) :
    markSubsetPartition V cls h = classFieldWeight V cls h := by
  classical
  refine V.strongInductionOn ?_
  intro V ih
  by_cases hv : V = ∅
  · subst V
    simp [markSubsetPartition, classFieldWeight, markSubsetWeight]
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hv
  let W := V.erase a
  let R := W.filter (fun b => cls b ≠ cls a)
  have hWV : W ⊂ V := Finset.erase_ssubset ha
  have hRV : R ⊂ V := (Finset.filter_subset _ _).trans_ssubset hWV
  have haW : a ∉ W := Finset.not_mem_erase _ _
  have hV : insert a W = V := Finset.insert_erase ha
  calc
    markSubsetPartition V cls h = markSubsetPartition W cls h +
        h * markSubsetPartition R cls h := by
      rw [← hV, markSubsetPartition_insert W cls h haW]
    _ = classFieldWeight W cls h + h * classFieldWeight R cls h := by rw [ih W hWV, ih R hRV]
    _ = classFieldWeight V cls h := by
      rw [classFieldWeight_factor W cls (cls a), ← hV, classFieldWeight_factor (insert a W) cls (cls a)]
      simp only [Finset.filter_insert, eq_self, if_true, ne_eq, not_true_eq_false, if_false]
      have hna : a ∉ W.filter (fun b => cls b = cls a) :=
        fun hm => haW (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_not_mem hna, Nat.cast_add, Nat.cast_one]
      simp only [R]
      ring

/-- The mark partition polynomial equals the product of the single-class
factors. The sum ranges over subsets with distinct class labels. -/
theorem sum_distinct_marks_eq_classFieldWeight {A X : Type*} [DecidableEq A] [DecidableEq X]
    (V : Finset A) (cls : A → X) (h : ℝ) :
    (∑ M ∈ V.powerset, if (↑M : Set A).InjOn cls then h ^ M.card else 0) =
      classFieldWeight V cls h :=
  markSubsetPartition_eq_classFieldWeight V cls h

end ArborealGas
