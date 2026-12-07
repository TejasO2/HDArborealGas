import ArborealGas.Marks
import ArborealGas.StrongRayleigh

/-! # Conditioning away the added marks -/

namespace ArborealGas

open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The indicator that none of the coordinates in `W` is marked. -/
def noMarked (W A : Finset V) : ℝ := if A ∩ W = ∅ then 1 else 0

/-- The mass after conditioning on the absence of all marks in `W`. -/
noncomputable def conditionNoMarks (m : Finset V → ℝ) (W : Finset V) (A : Finset V) : ℝ :=
  m A * noMarked W A / markExpectation m (noMarked W)

private theorem markExpectation_conditionNoMarks (m : Finset V → ℝ) (W : Finset V)
    (f : Finset V → ℝ) :
    markExpectation (conditionNoMarks m W) f =
      markExpectation m (fun A => f A * noMarked W A) / markExpectation m (noMarked W) := by
  simp only [markExpectation, conditionNoMarks]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  ring

omit [Fintype V] in
private theorem allMarked_eq_of_inter_eq {U S A B : Finset V} (hS : S ⊆ U)
    (h : A ∩ U = B ∩ U) : allMarked S A = allMarked S B := by
  have hsubset (X : Finset V) : S ⊆ X ↔ S ⊆ X ∩ U := by
    constructor
    · intro hX a ha
      exact Finset.mem_inter.mpr ⟨hX ha, hS ha⟩
    · intro hX a ha
      exact (Finset.mem_inter.mp (hX ha)).1
  simp only [allMarked, hsubset A, hsubset B, h]

omit [Fintype V] in
private theorem partlyMarked_monotone (W : Finset V) :
    Monotone (fun A => (1 : ℝ) - noMarked W A) := by
  intro A B h
  by_cases hb : B ∩ W = ∅
  · have ha : A ∩ W = ∅ := Finset.subset_empty.mp (by
      rw [← hb]
      exact Finset.inter_subset_inter h (fun _ hw => hw))
    simp [noMarked, ha, hb]
  · by_cases ha : A ∩ W = ∅ <;> simp [noMarked, ha, hb]

private theorem markExpectation_mono_conditionNoMarks
    (negativeAssociation : StrongRayleighNegativeAssociation)
    (m : Finset V → ℝ) (hnonneg : ∀ A, 0 ≤ m A) (hmass : (∑ A, m A) = 1)
    (hstable : StronglyRayleigh m) {S W : Finset V} (hSW : Disjoint S W)
    (hW : 0 < markExpectation m (noMarked W)) (f : Finset V → ℝ) (hf : Monotone f)
    (hlocal : ∀ A B, A ∩ S = B ∩ S → f A = f B) :
    markExpectation m f ≤ markExpectation (conditionNoMarks m W) f := by
  let g (A : Finset V) := (1 : ℝ) - noMarked W A
  have hg := negativeAssociation V m hnonneg hmass hstable S W hSW f g hf
    (partlyMarked_monotone W) hlocal (fun A B h => by simp only [g, noMarked, h])
  have hcomp : markExpectation m g = 1 - markExpectation m (noMarked W) := by
    simpa only [markExpectation, g, mul_sub, mul_one, Finset.sum_sub_distrib] using
      congrArg (fun t : ℝ => t - markExpectation m (noMarked W)) hmass
  have hprod : markExpectation m (fun A => f A * g A) =
      markExpectation m f - markExpectation m (fun A => f A * noMarked W A) := by
    simp only [markExpectation, g, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hcomp, hprod] at hg
  rw [markExpectation_conditionNoMarks, le_div_iff₀ hW]
  linarith

private theorem markExpectation_sub (m : Finset V → ℝ) (f g : Finset V → ℝ) :
    markExpectation m (fun A => f A - g A) = markExpectation m f - markExpectation m g := by
  simp only [markExpectation, mul_sub, Finset.sum_sub_distrib]

private theorem markExpectation_sum (m : Finset V → ℝ) (S : Finset V)
    (f : V → Finset V → ℝ) :
    markExpectation m (fun A => ∑ i ∈ S, f i A) = ∑ i ∈ S, markExpectation m (f i) := by
  simp only [markExpectation, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Negative association gives both inequalities for test-mark probabilities
when conditioning on the absence of marks in a disjoint set. -/
theorem markSqueeze_conditionNoMarks (negativeAssociation : StrongRayleighNegativeAssociation)
    (m : Finset V → ℝ) (hnonneg : ∀ A, 0 ≤ m A) (hmass : (∑ A, m A) = 1)
    (hstable : StronglyRayleigh m) {S W : Finset V} (hSW : Disjoint S W)
    (hW : 0 < markExpectation m (noMarked W)) :
    let p (U : Finset V) := markExpectation m (allMarked U)
    let q (U : Finset V) := markExpectation (conditionNoMarks m W) (allMarked U)
    0 ≤ q S - p S ∧ q S - p S ≤ ∑ i ∈ S, (q {i} - p {i}) := by
  dsimp only
  have fmono : Monotone (allMarked S) := fun _ _ h => allMarked_le h
  have hf := markExpectation_mono_conditionNoMarks negativeAssociation m hnonneg hmass hstable
    hSW hW (allMarked S) fmono (fun _ _ => allMarked_eq_of_inter_eq (Finset.Subset.refl S))
  let g (A : Finset V) := (∑ i ∈ S, allMarked {i} A) - allMarked S A
  have gmono : Monotone g := by
    intro A B h
    have hle := allMarked_sub_le_singletons S A B h
    rw [Finset.sum_sub_distrib] at hle
    dsimp [g]
    linarith
  have glocal (A B : Finset V) (h : A ∩ S = B ∩ S) : g A = g B := by
    unfold g
    rw [allMarked_eq_of_inter_eq (Finset.Subset.refl S) h]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact allMarked_eq_of_inter_eq (Finset.singleton_subset_iff.mpr hi) h
  have hg := markExpectation_mono_conditionNoMarks negativeAssociation m hnonneg hmass hstable
    hSW hW g gmono glocal
  unfold g at hg
  simp only [markExpectation_sub, markExpectation_sum] at hg
  rw [Finset.sum_sub_distrib]
  exact ⟨sub_nonneg.mpr hf, by linarith⟩

/-- Divide out the probability of retaining each test label. The same
statement applies to joint laws on a sum type of test and added labels. -/
theorem scaledMarkSqueeze_conditionNoMarks (negativeAssociation : StrongRayleighNegativeAssociation)
    (m : Finset V → ℝ) (hnonneg : ∀ A, 0 ≤ m A) (hmass : (∑ A, m A) = 1)
    (hstable : StronglyRayleigh m) {S W : Finset V} (hSW : Disjoint S W) (hS : S.Nonempty)
    (hW : 0 < markExpectation m (noMarked W)) (pLarge pSmall : Finset V → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hLarge : ∀ U ⊆ S, markExpectation m (allMarked U) = ε ^ U.card * pLarge U)
    (hSmall : ∀ U ⊆ S, markExpectation (conditionNoMarks m W) (allMarked U) =
      ε ^ U.card * pSmall U) :
    0 ≤ pSmall S - pLarge S ∧ pSmall S - pLarge S ≤
      (ε⁻¹) ^ (S.card - 1) * ∑ i ∈ S, (pSmall {i} - pLarge {i}) := by
  obtain ⟨hlo, hup⟩ := markSqueeze_conditionNoMarks negativeAssociation m hnonneg hmass hstable hSW hW
  dsimp only at hlo hup
  rw [hLarge S (Finset.Subset.refl S), hSmall S (Finset.Subset.refl S), ← mul_sub] at hlo hup
  have hs : ∑ i ∈ S, (markExpectation (conditionNoMarks m W) (allMarked {i}) -
      markExpectation m (allMarked {i})) = ε * ∑ i ∈ S, (pSmall {i} - pLarge {i}) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hLarge _ (Finset.singleton_subset_iff.mpr hi),
      hSmall _ (Finset.singleton_subset_iff.mpr hi), Finset.card_singleton, pow_one, mul_sub]
  rw [hs] at hup
  constructor
  · exact nonneg_of_mul_nonneg_right hlo (pow_pos hε _)
  · have hcard : S.card = (S.card - 1) + 1 :=
      (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
    have hpow : ε ^ S.card = ε ^ (S.card - 1) * ε :=
      (congrArg (fun n : ℕ => ε ^ n) hcard).trans (pow_succ _ _)
    have hcancel : ε ^ (S.card - 1) * (pSmall S - pLarge S) ≤
        ∑ i ∈ S, (pSmall {i} - pLarge {i}) := by
      apply (mul_le_mul_left hε).mp
      calc
        ε * (ε ^ (S.card - 1) * (pSmall S - pLarge S)) =
            ε ^ S.card * (pSmall S - pLarge S) := by rw [hpow]; ring
        _ ≤ _ := hup
    have hdiv := (le_div_iff₀ (pow_pos hε (S.card - 1))).mpr
      (by rwa [mul_comm (pSmall S - pLarge S)] :
        (pSmall S - pLarge S) * ε ^ (S.card - 1) ≤
          ∑ i ∈ S, (pSmall {i} - pLarge {i}))
    simpa only [div_eq_mul_inv, inv_pow, mul_comm] using hdiv

/-- Splitting a site field into test and added labels preserves stability once
its generating polynomial is expressed by this affine substitution. Every
site has a positive test coefficient, so the constant may be any real number. -/
theorem StronglyRayleigh.of_affineMarkSplit {m : Finset V → ℝ} (hm : StronglyRayleigh m)
    {joint : Finset (V ⊕ V) → ℝ} {normalization : ℂ} (hnormalization : normalization ≠ 0)
    (base test added : V → ℝ) (htest : ∀ a, 0 < test a) (hadded : ∀ a, 0 ≤ added a)
    (hpoly : ∀ z, markGeneratingPolynomial joint z = normalization *
      markGeneratingPolynomial m (fun a => (base a : ℂ) + (test a : ℂ) * z (.inl a) +
        (added a : ℂ) * z (.inr a))) : StronglyRayleigh joint := by
  intro z hz
  rw [hpoly]
  refine mul_ne_zero hnormalization (hm _ ?_)
  intro a
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, zero_add]
  exact add_pos_of_pos_of_nonneg (mul_pos (htest a) (hz (.inl a)))
    (mul_nonneg (hadded a) (hz (.inr a)).le)

end ArborealGas
