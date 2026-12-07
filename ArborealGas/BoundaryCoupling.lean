import ArborealGas.Marks

/-!
# Combining the couplings for successive boundary pins

Each pin changes at most one interior mark. This module expresses that
deterministic discrepancy bound at both sides of the common pinned law.
-/

namespace ArborealGas

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- The sites where the two configurations of marks disagree. -/
def differingMarks (X Y : Finset V) : Finset V :=
  (X \ Y) ∪ (Y \ X)

@[simp] theorem differingMarks_self (X : Finset V) : differingMarks X X = ∅ := by
  simp [differingMarks]

theorem differingMarks_symm (X Y : Finset V) : differingMarks X Y = differingMarks Y X := by
  exact Finset.union_comm ..

theorem differingMarks_congr_outside {X Y : Finset V} {x : V}
    (hx : x ∉ differingMarks X Y) : x ∈ X ↔ x ∈ Y := by
  unfold differingMarks at hx
  simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and] at hx
  exact ⟨fun h => not_not.mp (hx.1 h),fun h => not_not.mp (hx.2 h)⟩

theorem differingMarks_subset_union (X Y Z : Finset V) :
    differingMarks X Z ⊆ differingMarks X Y ∪ differingMarks Y Z := by
  intro x hx
  simp only [differingMarks, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
  by_cases hy : x ∈ Y
  · rcases hx with ⟨hX,hZ⟩ | ⟨hZ,hX⟩
    · exact Or.inr (Or.inl ⟨hy,hZ⟩)
    · exact Or.inl (Or.inr ⟨hy,hX⟩)
  · rcases hx with ⟨hX,hZ⟩ | ⟨hZ,hX⟩
    · exact Or.inl (Or.inl ⟨hX,hy⟩)
    · exact Or.inr (Or.inr ⟨hZ,hy⟩)

theorem card_differingMarks_triangle (X Y Z : Finset V) :
    (differingMarks X Z).card ≤ (differingMarks X Y).card + (differingMarks Y Z).card :=
  (Finset.card_le_card (differingMarks_subset_union X Y Z)).trans (Finset.card_union_le _ _)

namespace FiniteCoupling

/-- Reverse a finite coupling, swapping its left and right marginals. -/
def flip {A B : Type*} [Fintype A] [Fintype B] {m : A → ℝ} {n : B → ℝ}
    {r : A → B → Prop} (π : FiniteCoupling m n r) :
    FiniteCoupling n m (fun b a => r a b) where
  mass b a := π.mass a b
  mass_nonneg b a := π.mass_nonneg a b
  left_marginal b := π.right_marginal b
  right_marginal a := π.left_marginal a
  supported b a h := π.supported a b h

/-- Mix the diagonal and zero-versus-one couplings to replace one random
pin bit by the value one. The inputs are the two conditional laws on
all unaffected labels. -/
noncomputable def forceOne {A : Type*} [Fintype A]
    {m₀ m₁ : A → ℝ} (hm₁ : ∀ a, 0 ≤ m₁ a)
    {r : A → A → Prop} (hrefl : Reflexive r) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (coupling : FiniteCoupling m₀ m₁ r) :
    FiniteCoupling (fun a => p * m₁ a + (1 - p) * m₀ a) m₁ r := by
  have hm : (fun a => p * m₁ a + (1 - p) * m₁ a) = m₁ := by
    funext a
    ring
  exact cast (congrArg (fun q =>
    FiniteCoupling (fun a => p * m₁ a + (1 - p) * m₀ a) q r) hm)
    ((diagonal m₁ hm₁ r hrefl).blend coupling p (1 - p) hp₀ (sub_nonneg.mpr hp₁))

/-- Following a sequence of single-bit couplings bounds the number of
interior discrepancies by the number of steps. -/
noncomputable def iterateBoundedMarks {A : Type*} [Fintype A]
    (mark : A → Finset V) (p : ℕ → A → ℝ) (h₀ : ∀ a, 0 ≤ p 0 a)
    (oneStep : ∀ j, FiniteCoupling (p j) (p (j + 1))
      (fun a b => (differingMarks (mark a) (mark b)).card ≤ 1)) :
    (j : ℕ) → FiniteCoupling (p 0) (p j)
      (fun a b => (differingMarks (mark a) (mark b)).card ≤ j)
  | 0 => diagonal (p 0) h₀ _ (by intro a; simp)
  | j + 1 =>
    ((iterateBoundedMarks mark p h₀ oneStep j).glue (oneStep j)).weaken (by
      rintro a c ⟨b, hab, hbc⟩
      exact (card_differingMarks_triangle (mark a) (mark b) (mark c)).trans
        (Nat.add_le_add hab hbc))

/-- Combining independent sequences of pins through their common
pinned mark law adds the discrepancy costs of the two sequences. -/
noncomputable def glueBoundaryPins {A : Type*} [Fintype A]
    (mark : A → Finset V) {m n r : A → ℝ} {k l : ℕ}
    (π : FiniteCoupling m r (fun a b => (differingMarks (mark a) (mark b)).card ≤ k))
    (ρ : FiniteCoupling n r (fun a b => (differingMarks (mark a) (mark b)).card ≤ l)) :
    FiniteCoupling m n (fun a b => (differingMarks (mark a) (mark b)).card ≤ k + l) :=
  (π.glue ρ.flip).weaken (by
    rintro a c ⟨b, hab, hcb⟩
    rw [differingMarks_symm] at hcb
    exact (card_differingMarks_triangle (mark a) (mark b) (mark c)).trans (Nat.add_le_add hab hcb))

end FiniteCoupling

section TranslatedPatterns

variable [AddCommGroup V]

/-- The spatial probability bound with a coupling as its single support input. -/
theorem boundaryFieldEstimate_of_coupling {A B : Type*} [Fintype A] [Fintype B]
    {m : A → ℝ} {n : B → ℝ} (X : A → Finset V) (Y : B → Finset V) (K : ℕ)
    (π : FiniteCoupling m n (fun a b => (differingMarks (X a) (Y b)).card ≤ K))
    (hm : ∑ a, m a = 1) (shifts U : Finset V) {h : ℝ} (hh : 0 < h)
    (q p : V → ℝ)
    (hX : ∀ a ∈ shifts, weightedMarked Finset.univ m X (translatedPattern a U) = h ^ U.card * q a)
    (hY : ∀ a ∈ shifts, weightedMarked Finset.univ n Y (translatedPattern a U) = h ^ U.card * p a) :
    (∑ a ∈ shifts, |q a - p a|) ≤ (U.card : ℝ) * (K : ℝ) / h ^ U.card := by
  classical
  let mass (ab : A × B) := π.mass ab.1 ab.2
  let samples := (Finset.univ : Finset (A × B)).filter (fun ab => 0 < mass ab)
  let left (ab : A × B) := X ab.1
  let right (ab : A × B) := Y ab.2
  let bad (ab : A × B) := differingMarks (left ab) (right ab)
  have htest (a : A) (b : B) (f : ℝ) :
      (if 0 < π.mass a b then π.mass a b * f else 0) = π.mass a b * f := by
    by_cases h : 0 < π.mass a b
    · simp [h]
    · have hz := le_antisymm (le_of_not_gt h) (π.mass_nonneg a b)
      simp [h,hz]
  have htotal : ∑ ab ∈ samples, mass ab = 1 := by
    have htestMass (a : A) (b : B) : (if 0 < π.mass a b then π.mass a b else 0) = π.mass a b :=
      by simpa only [mul_one] using htest a b 1
    simp only [samples, Finset.sum_filter, Fintype.sum_prod_type, mass, htestMass,
      π.left_marginal, hm]
  have hleft (T : Finset V) :
      weightedMarked samples mass left T = weightedMarked Finset.univ m X T := by
    unfold weightedMarked samples
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [mass, left, htest]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, π.left_marginal]
  have hright (T : Finset V) :
      weightedMarked samples mass right T = weightedMarked Finset.univ n Y T := by
    unfold weightedMarked samples
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [mass, right, htest]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul, π.right_marginal]
  exact boundaryFieldEstimate shifts U samples mass left right bad K hh q p
    (fun ab _ => π.mass_nonneg ab.1 ab.2) htotal
    (fun _ _ _ hi => differingMarks_congr_outside hi)
    (fun ab hab => π.supported ab.1 ab.2 (Finset.mem_filter.mp hab).2)
    (fun a ha => (hleft _).trans (hX a ha)) (fun a ha => (hright _).trans (hY a ha))

end TranslatedPatterns

end ArborealGas
