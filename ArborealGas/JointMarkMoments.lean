import ArborealGas.JointMarkPolynomial

/-! # Exact test-mark moments of the joint law -/

namespace ArborealGas

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem markGeneratingPolynomial_injective :
    Function.Injective (markGeneratingPolynomial (V := V)) := by
  intro c d h
  have hzero (z : V → ℂ) : markGeneratingPolynomial (fun A => c A - d A) z = 0 := by
    simp only [markGeneratingPolynomial, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun h z)
  have hzero' (z : V → ℂ) : markGeneratingPolynomial (fun A => d A - c A) z = 0 := by
    simp only [markGeneratingPolynomial, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun h.symm z)
  funext T
  exact le_antisymm (sub_nonneg.mp (markCoefficient_nonneg_of_eval_nonneg (fun A => d A - c A)
    (fun z _ => by rw [hzero']; simp) T)) (sub_nonneg.mp
      (markCoefficient_nonneg_of_eval_nonneg (fun A => c A - d A)
        (fun z _ => by rw [hzero]; simp) T))

private theorem ofReal_ite_zero (p : Prop) [Decidable p] (x : ℝ) :
    ((if p then x else 0 : ℝ) : ℂ) = if p then (x : ℂ) else 0 := by
  by_cases hp : p <;> simp [hp]

/-- The all-test observable with a weight `r` per added mark. Putting
`r = 0` counts exactly the configurations with no added marks. -/
noncomputable def testMarkMoment (m : Finset (V ⊕ V) → ℝ) (r : ℝ) (U : Finset V) : ℝ :=
  ∑ T, if U ⊆ T.toLeft then m T * r ^ T.toRight.card else 0

/-- The coefficients after substituting `b + e*z` in the old variables. -/
noncomputable def affineMarkCoefficient (m : Finset V → ℝ) (b e : V → ℝ) (U : Finset V) : ℝ :=
  ∑ A, if U ⊆ A then m A * (∏ i ∈ U, e i) * ∏ a ∈ A \ U, b a else 0

private theorem markGeneratingPolynomial_affineMarkCoefficient
    (m : Finset V → ℝ) (b e : V → ℝ) (z : V → ℂ) :
    markGeneratingPolynomial (affineMarkCoefficient m b e) z =
      markGeneratingPolynomial m (fun a => (e a : ℂ) * z a + b a) := by
  classical
  unfold markGeneratingPolynomial affineMarkCoefficient
  push_cast
  simp only [Finset.sum_mul, ofReal_ite_zero, Complex.ofReal_mul, Complex.ofReal_prod,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_filter, show Finset.univ.filter (· ⊆ A) = A.powerset by ext U; simp,
    Finset.prod_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.prod_mul_distrib]
  ring

private theorem markGeneratingPolynomial_testMarkMoment
    (m : Finset (V ⊕ V) → ℝ) (r : ℝ) (z : V → ℂ) :
    markGeneratingPolynomial (testMarkMoment m r) z =
      markGeneratingPolynomial m (Sum.elim (fun a => z a + 1) (fun _ => (r : ℂ))) := by
  classical
  unfold markGeneratingPolynomial testMarkMoment
  push_cast
  simp only [Finset.sum_mul, ofReal_ite_zero, Complex.ofReal_mul, Complex.ofReal_pow,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.sum_filter,
    show Finset.univ.filter (· ⊆ T.toLeft) = T.toLeft.powerset by ext U; simp,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.prod_add_one, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro U _
  ring

/-- Exact joint all-test moments before normalization. The test weight
is factored at each specified site and the other sites carry the field
`b + e + r*Δ`. This applies both to the entire sample and to the event
with no added marks. -/
theorem testMarkMoment_jointMarkCoefficient (m : Finset V → ℝ) (b e Δ : V → ℝ)
    (r : ℝ) (U : Finset V) :
    testMarkMoment (jointMarkCoefficient m b e Δ) r U =
      (∏ i ∈ U, e i) *
        ∑ A, if U ⊆ A then m A * ∏ a ∈ A \ U, (b a + e a + Δ a * r) else 0 := by
  have h : testMarkMoment (jointMarkCoefficient m b e Δ) r =
      affineMarkCoefficient m (fun a => b a + e a + Δ a * r) e := by
    apply markGeneratingPolynomial_injective
    funext z
    rw [markGeneratingPolynomial_testMarkMoment, jointMarkCoefficient_polynomial,
      markGeneratingPolynomial_affineMarkCoefficient]
    congr 1
    funext a
    push_cast
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  rw [h, affineMarkCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : U ⊆ A <;> simp [hA, mul_left_comm, mul_assoc]

end ArborealGas
