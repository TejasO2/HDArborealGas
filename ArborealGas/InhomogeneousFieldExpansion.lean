import ArborealGas.FiniteFieldWeight
import Mathlib.Data.Finset.Powerset

/-!
# Weighted optional marks

Each class contributes one unmarked choice and one choice of a mark
at each vertex. The identity holds for signed activities as a finite
polynomial identity.
-/

namespace ArborealGas

open Finset Set

/-- The product of single-class factors at arbitrary site activities. -/
noncomputable def weightedClassFieldWeight {A X : Type*} [DecidableEq X] (V : Finset A)
    (cls : A → X) (t : A → ℝ) : ℝ :=
  ∏ x ∈ V.image cls, (1 + ∑ a ∈ V.filter (fun a => cls a = x), t a)

private noncomputable def markSubsetWeight {A X : Type*} [DecidableEq A] [DecidableEq X]
    (cls : A → X) (t : A → ℝ) (M : Finset A) : ℝ :=
  if (↑M : Set A).InjOn cls then ∏ a ∈ M, t a else 0

private noncomputable def markSubsetPartition {A X : Type*} [DecidableEq A] [DecidableEq X]
    (V : Finset A) (cls : A → X) (t : A → ℝ) : ℝ :=
  ∑ M ∈ V.powerset, markSubsetWeight cls t M

private theorem weightedClassFieldWeight_factor {A X : Type*} [DecidableEq X]
    (V : Finset A) (cls : A → X) (x : X) (t : A → ℝ) :
    weightedClassFieldWeight V cls t =
      (1 + ∑ a ∈ V.filter (fun a => cls a = x), t a) *
        weightedClassFieldWeight (V.filter (fun a => cls a ≠ x)) cls t := by
  classical
  let f (y : X) := 1 + ∑ a ∈ V.filter (fun a => cls a = y), t a
  have he : (V.filter (fun a => cls a ≠ x)).image cls = (V.image cls).erase x := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨a, ⟨ha, hax⟩, rfl⟩
      exact ⟨hax, ⟨a, ha, rfl⟩⟩
    · rintro ⟨hyx, a, ha, rfl⟩
      exact ⟨a, ⟨ha, hyx⟩, rfl⟩
  have hr : weightedClassFieldWeight (V.filter (fun a => cls a ≠ x)) cls t =
      ∏ y ∈ (V.image cls).erase x, f y := by
    unfold weightedClassFieldWeight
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
    simp only [Finset.erase_eq_of_not_mem hx, f, hf, Finset.sum_empty, add_zero, one_mul]

private theorem markSubsetPartition_insert {A X : Type*} [DecidableEq A] [DecidableEq X]
    (V : Finset A) (cls : A → X) (t : A → ℝ) {a : A} (ha : a ∉ V) :
    markSubsetPartition (insert a V) cls t = markSubsetPartition V cls t +
      t a * markSubsetPartition (V.filter (fun b => cls b ≠ cls a)) cls t := by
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
      markSubsetWeight cls t (insert a M) =
        if M ⊆ W then t a * markSubsetWeight cls t M else 0 := by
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
        mul_zero, Finset.prod_insert (hN hM)]
  have hp : V.powerset.filter (fun M => M ⊆ W) = W.powerset := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact and_iff_right_of_imp (fun hm => hm.trans (Finset.filter_subset _ _))
  unfold markSubsetPartition
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hi]
  apply congrArg (fun x => (∑ M ∈ V.powerset, markSubsetWeight cls t M) + x)
  calc
    _ = ∑ M ∈ V.powerset, if M ⊆ W then t a * markSubsetWeight cls t M else 0 :=
      Finset.sum_congr rfl fun M hM => hterm hM
    _ = _ := by
      rw [← Finset.sum_filter, hp, Finset.mul_sum]

private theorem markSubsetPartition_eq_weightedClassFieldWeight {A X : Type*}
    [DecidableEq A] [DecidableEq X] (V : Finset A) (cls : A → X) (t : A → ℝ) :
    markSubsetPartition V cls t = weightedClassFieldWeight V cls t := by
  classical
  refine V.strongInductionOn ?_
  intro V ih
  by_cases hv : V = ∅
  · subst V
    simp [markSubsetPartition, weightedClassFieldWeight, markSubsetWeight]
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hv
  let W := V.erase a
  let R := W.filter (fun b => cls b ≠ cls a)
  have hWV : W ⊂ V := Finset.erase_ssubset ha
  have hRV : R ⊂ V := (Finset.filter_subset _ _).trans_ssubset hWV
  have haW : a ∉ W := Finset.not_mem_erase _ _
  have hV : insert a W = V := Finset.insert_erase ha
  calc
    markSubsetPartition V cls t = markSubsetPartition W cls t +
        t a * markSubsetPartition R cls t := by
      rw [← hV, markSubsetPartition_insert W cls t haW]
    _ = weightedClassFieldWeight W cls t + t a * weightedClassFieldWeight R cls t := by rw [ih W hWV, ih R hRV]
    _ = weightedClassFieldWeight V cls t := by
      rw [weightedClassFieldWeight_factor W cls (cls a), ← hV, weightedClassFieldWeight_factor (insert a W) cls (cls a)]
      simp only [Finset.filter_insert, eq_self, if_true, ne_eq, not_true_eq_false, if_false]
      have hna : a ∉ W.filter (fun b => cls b = cls a) :=
        fun hm => haW (Finset.mem_filter.mp hm).1
      rw [Finset.sum_insert hna]
      simp only [R]
      ring

/-- The mark partition polynomial equals the product of the single-class
factors. The sum ranges over subsets with distinct class labels. -/
theorem sum_distinct_weighted_marks_eq_weightedClassFieldWeight {A X : Type*} [DecidableEq A] [DecidableEq X]
    (V : Finset A) (cls : A → X) (t : A → ℝ) :
    (∑ M ∈ V.powerset, if (↑M : Set A).InjOn cls then ∏ a ∈ M, t a else 0) =
      weightedClassFieldWeight V cls t :=
  markSubsetPartition_eq_weightedClassFieldWeight V cls t

end ArborealGas
