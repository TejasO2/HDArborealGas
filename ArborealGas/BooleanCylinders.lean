import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! Finite intersections of positive coordinate events determine a Boolean law. -/

namespace ArborealGas

open MeasureTheory Set MeasurableSpace

/-- A Boolean indicator of a measurable set is measurable. -/
theorem measurable_decide_mem {X : Type*} [MeasurableSpace X] {s : Set X}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    Measurable (fun x => decide (x ∈ s)) := by
  apply measurable_to_bool
  have h : (fun x => decide (x ∈ s)) ⁻¹' {true} = s := by
    ext x
    simp
  rw [h]
  exact hs

/-- The cylinder in which all listed coordinates are true. -/
def trueCylinder {I : Type*} (S : Finset I) : Set (I → Bool) :=
  {x | ∀ i ∈ S, x i = true}

@[simp] theorem trueCylinder_empty {I : Type*} :
    trueCylinder (∅ : Finset I) = (univ : Set (I → Bool)) := by
  ext x
  simp [trueCylinder]

theorem measurableSet_trueCylinder {I : Type*} (S : Finset I) :
    MeasurableSet (trueCylinder S) := by
  have h : trueCylinder S = ⋂ i : S, {x : I → Bool | x i.val = true} := by
    ext x
    simp [trueCylinder]
  rw [h]
  apply MeasurableSet.iInter
  intro i
  have hEval : Measurable (fun x : I → Bool => x i.val) := measurable_pi_apply i.val
  exact hEval (measurableSet_singleton true)

private theorem trueCylinder_union {I : Type*} [DecidableEq I] (S T : Finset I) :
    trueCylinder (S ∪ T) = trueCylinder S ∩ trueCylinder T := by
  ext x
  simp [trueCylinder, or_imp, forall_and]

private theorem generateFrom_trueCylinder {I : Type*} :
    (inferInstance : MeasurableSpace (I → Bool)) =
      generateFrom (range (@trueCylinder I)) := by
  classical
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply generateFrom_le
    rintro _ ⟨i, A, _, rfl⟩
    rw [show @Function.eval I (fun _ => Bool) i ⁻¹' A =
        {x : I → Bool | x i ∈ A} from rfl]
    have hc : @MeasurableSet (I → Bool) (generateFrom (range (@trueCylinder I)))
        (trueCylinder {i}) := measurableSet_generateFrom ⟨{i}, rfl⟩
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
    · have he : {x : I → Bool | x i ∈ A} = univ := by
        ext x
        cases hi : x i <;> simp [hi, ht, hf]
      rw [he]
      exact MeasurableSet.univ
    · have he : {x : I → Bool | x i ∈ A} = trueCylinder {i} := by
        ext x
        cases hi : x i <;> simp [hi, ht, hf, trueCylinder]
      rw [he]
      exact hc
    · have he : {x : I → Bool | x i ∈ A} = (trueCylinder {i})ᶜ := by
        ext x
        cases hi : x i <;> simp [hi, ht, hf, trueCylinder]
      rw [he]
      exact hc.compl
    · have he : {x : I → Bool | x i ∈ A} = ∅ := by
        ext x
        cases hi : x i <;> simp [hi, ht, hf]
      rw [he]
      exact @MeasurableSet.empty (I → Bool) (generateFrom (range trueCylinder))
  · exact generateFrom_le (by rintro _ ⟨S, rfl⟩; exact measurableSet_trueCylinder S)

/-- Equality on all positive finite-coordinate cylinders implies equality of
finite measures on a product of Boolean spaces. -/
theorem measure_eq_of_trueCylinder {I : Type*} (μ ν : Measure (I → Bool))
    [IsFiniteMeasure μ] (h : ∀ S : Finset I, μ (trueCylinder S) = ν (trueCylinder S)) :
    μ = ν := by
  classical
  apply Measure.ext_of_generateFrom_of_iUnion (range (@trueCylinder I))
    (fun _ : ℕ => univ) generateFrom_trueCylinder
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _
    exact ⟨S ∪ T, trueCylinder_union S T⟩
  · exact iUnion_const _
  · exact fun _ => ⟨∅, trueCylinder_empty⟩
  · exact fun _ => measure_ne_top _ _
  · rintro _ ⟨S, rfl⟩
    exact h S

end ArborealGas
