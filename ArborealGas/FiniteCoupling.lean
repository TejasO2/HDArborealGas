import Mathlib

/-!
# Combining the successive finite mark couplings

Stochastic covering gives the coupling for one conditioning. This module
proves the gluing step on finite configuration spaces. The relation in the
support can record inclusion or a bound on coordinate discrepancies.
-/

open scoped BigOperators

namespace ArborealGas

/-- A nonnegative finite matrix with specified marginals and support. -/
structure FiniteCoupling {A B : Type*} [Fintype A] [Fintype B]
    (m : A → ℝ) (n : B → ℝ) (r : A → B → Prop) where
  mass : A → B → ℝ
  mass_nonneg : ∀ a b, 0 ≤ mass a b
  left_marginal : ∀ a, ∑ b, mass a b = m a
  right_marginal : ∀ b, ∑ a, mass a b = n b
  supported : ∀ a b, 0 < mass a b → r a b

namespace FiniteCoupling

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable {m : A → ℝ} {n : B → ℝ} {o : C → ℝ}
variable {r : A → B → Prop} {s : B → C → Prop} {t : A → B → Prop}

def weaken (π : FiniteCoupling m n r) (h : ∀ a b, r a b → t a b) :
    FiniteCoupling m n t where
  mass := π.mass
  mass_nonneg := π.mass_nonneg
  left_marginal := π.left_marginal
  right_marginal := π.right_marginal
  supported a b hab := h a b (π.supported a b hab)

/-- A nonnegative mixture of couplings preserves their common support
relation and mixes the marginals with the same coefficients. -/
def blend {m' : A → ℝ} {n' : B → ℝ}
    (π : FiniteCoupling m n r) (ρ : FiniteCoupling m' n' r)
    (α κ : ℝ) (hα : 0 ≤ α) (hκ : 0 ≤ κ) :
    FiniteCoupling (fun a => α * m a + κ * m' a)
      (fun b => α * n b + κ * n' b) r where
  mass a b := α * π.mass a b + κ * ρ.mass a b
  mass_nonneg a b := add_nonneg (mul_nonneg hα (π.mass_nonneg a b))
    (mul_nonneg hκ (ρ.mass_nonneg a b))
  left_marginal a := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      π.left_marginal, ρ.left_marginal]
  right_marginal b := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      π.right_marginal, ρ.right_marginal]
  supported a b hab := by
    by_cases h : 0 < π.mass a b
    · exact π.supported a b h
    · have hz : π.mass a b = 0 := le_antisymm (le_of_not_gt h) (π.mass_nonneg a b)
      rw [hz, mul_zero, zero_add] at hab
      have hpos : 0 < ρ.mass a b := by
        by_contra hn
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hκ (le_of_not_gt hn))) hab
      exact ρ.supported a b hpos

/-- The intermediate sample is shared. The quotient is assigned weight
zero when its denominator is zero, as for real division in Lean. -/
noncomputable def glue (π : FiniteCoupling m n r) (ρ : FiniteCoupling n o s) :
    FiniteCoupling m o (fun a c => ∃ b, r a b ∧ s b c) where
  mass a c := ∑ b, π.mass a b * ρ.mass b c / n b
  mass_nonneg a c := by
    apply Finset.sum_nonneg
    intro b _
    have hb : 0 ≤ n b := by
      rw [← π.right_marginal b]
      exact Finset.sum_nonneg fun a _ => π.mass_nonneg a b
    exact div_nonneg (mul_nonneg (π.mass_nonneg a b) (ρ.mass_nonneg b c)) hb
  left_marginal a := by
    rw [Finset.sum_comm, ← π.left_marginal a]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_div, ← Finset.mul_sum, ρ.left_marginal]
    by_cases hb : n b = 0
    · have hle : π.mass a b ≤ n b := by
        rw [← π.right_marginal]
        exact Finset.single_le_sum (fun a _ => π.mass_nonneg a b) (Finset.mem_univ a)
      have hz : π.mass a b = 0 :=
        le_antisymm (by simpa only [hb] using hle) (π.mass_nonneg a b)
      simp [hb, hz]
    · exact mul_div_cancel_right₀ _ hb
  right_marginal c := by
    rw [Finset.sum_comm, ← ρ.right_marginal c]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_div, ← Finset.sum_mul, π.right_marginal, mul_comm (n b)]
    by_cases hb : n b = 0
    · have hle : ρ.mass b c ≤ n b := by
        rw [← ρ.left_marginal]
        exact Finset.single_le_sum (fun c _ => ρ.mass_nonneg b c) (Finset.mem_univ c)
      have hz : ρ.mass b c = 0 :=
        le_antisymm (by simpa only [hb] using hle) (ρ.mass_nonneg b c)
      simp [hb, hz]
    · exact mul_div_cancel_right₀ _ hb
  supported a c hac := by
    obtain ⟨b, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hac)
    have hπ : π.mass a b ≠ 0 := fun hz => hterm (by simp [hz])
    have hρ : ρ.mass b c ≠ 0 := fun hz => hterm (by simp [hz])
    exact ⟨b, π.supported a b (lt_of_le_of_ne (π.mass_nonneg a b) hπ.symm),
      ρ.supported b c (lt_of_le_of_ne (ρ.mass_nonneg b c) hρ.symm)⟩

noncomputable def diagonal (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (r : A → A → Prop) (hrefl : Reflexive r) : FiniteCoupling m m r := by
  classical
  exact
    { mass := fun a b => if a = b then m a else 0
      mass_nonneg := fun a b => by split <;> simp_all
      left_marginal := fun a => by simp
      right_marginal := fun b => by simp
      supported := fun a b hab => by
        by_cases h : a = b
        · subst b
          exact hrefl a
        · simp [h] at hab }

/-- Compose finitely many couplings with the same reflexive, transitive
support relation. This includes nesting under successive conditionings. -/
noncomputable def iterate (p : ℕ → A → ℝ) (hm : ∀ a, 0 ≤ p 0 a)
    (r : A → A → Prop) (hrefl : Reflexive r) (htrans : Transitive r)
    (oneStep : ∀ j, FiniteCoupling (p j) (p (j + 1)) r) :
    (j : ℕ) → FiniteCoupling (p 0) (p j) r
  | 0 => diagonal (p 0) hm r hrefl
  | j + 1 =>
      ((iterate p hm r hrefl htrans oneStep j).glue (oneStep j)).weaken
        (fun _ _ ⟨_, hab, hbc⟩ => htrans hab hbc)

end FiniteCoupling
end ArborealGas
