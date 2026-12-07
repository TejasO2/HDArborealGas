import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Deletion with an observable

A deletion bound for individual occupied sets gives a bound on the
partition function with an additional nonnegative factor. This lets the
field factor be evaluated on the smaller bulk forest.
-/

namespace ArborealGas

open Finset

theorem sum_powerset_union_le_of_erase {E : Type*} [DecidableEq E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (f : Finset E → ℝ) (hf : ∀ A, 0 ≤ f A)
    (hErase : ∀ a A, a ∉ A → f (insert a A) ≤ w a * f A) (V S : Finset E) :
    (∑ A ∈ (S ∪ V).powerset, f A) ≤
      (∏ a ∈ S, (1 + w a)) * (∑ A ∈ V.powerset, f A) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.insert_union, Finset.prod_insert ha]
    have hw' : 0 ≤ 1 + w a := add_nonneg zero_le_one (hw a)
    by_cases hm : a ∈ S ∪ V
    · rw [Finset.insert_eq_of_mem hm, mul_assoc]
      exact ih.trans (le_mul_of_one_le_left
        (mul_nonneg
          (Finset.prod_nonneg fun e _ => add_nonneg zero_le_one (hw e))
          (Finset.sum_nonneg fun A _ => hf A))
        (le_add_of_nonneg_right (hw a)))
    · have hd : Disjoint (S ∪ V).powerset ((S ∪ V).powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro B hB hI
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hI
        exact hm (Finset.mem_powerset.mp hB (Finset.mem_insert_self a C))
      have hinj : Set.InjOn (insert a : Finset E → Finset E) ↑(S ∪ V).powerset := by
        intro A hA B hB he
        have hnA : a ∉ A := fun h => hm (Finset.mem_powerset.mp hA h)
        have hnB : a ∉ B := fun h => hm (Finset.mem_powerset.mp hB h)
        simpa only [Finset.erase_insert hnA, Finset.erase_insert hnB] using
          congrArg (fun C : Finset E => C.erase a) he
      calc
        _ ≤ (1 + w a) * (∑ A ∈ (S ∪ V).powerset, f A) := by
          rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hinj,
            add_mul, one_mul, Finset.mul_sum]
          refine add_le_add_left (Finset.sum_le_sum fun A hA => ?_) _
          exact hErase a A (fun h => hm (Finset.mem_powerset.mp hA h))
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ih hw'

end ArborealGas
