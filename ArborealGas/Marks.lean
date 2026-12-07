import ArborealGas.FiniteCoupling

/-!
# The comparison of two marking fields

Lemma 5.1 of the draft uses real stability and stochastic covering to
produce nested test-mark sets at two fields. Here we verify the
component-factor substitution and scaling and the quantitative consequence
of such a coupling. The boundary estimate in Section 3 is also proved from
the coupled mark sets and the bound on the number of changed coordinates.
-/

open scoped BigOperators

namespace ArborealGas

variable {V Ω : Type*} [DecidableEq V]

/-- The indicator that every specified site is marked. -/
def allMarked (S marks : Finset V) : ℝ :=
  if S ⊆ marks then 1 else 0

theorem allMarked_le {S X Y : Finset V} (h : X ⊆ Y) :
    allMarked S X ≤ allMarked S Y := by
  by_cases hx : S ⊆ X
  · simp [allMarked, hx, hx.trans h]
  · by_cases hy : S ⊆ Y <;> simp [allMarked, hx, hy]

/-- When an all-sites event is gained, at least one specified mark is gained. -/
theorem allMarked_sub_le_singletons (S X Y : Finset V) (h : X ⊆ Y) :
    allMarked S Y - allMarked S X ≤
      ∑ i ∈ S, (allMarked {i} Y - allMarked {i} X) := by
  have hnonneg : ∀ i ∈ S, 0 ≤ allMarked {i} Y - allMarked {i} X :=
    fun _ _ => sub_nonneg.mpr (allMarked_le h)
  by_cases hx : S ⊆ X
  · simpa only [allMarked, if_pos hx, if_pos (hx.trans h), sub_self] using
      (Finset.sum_nonneg hnonneg : 0 ≤
        ∑ i ∈ S, (allMarked {i} Y - allMarked {i} X))
  · by_cases hy : S ⊆ Y
    · obtain ⟨i, hi, hn⟩ : ∃ i ∈ S, i ∉ X := by
        by_contra hc
        apply hx
        intro j hj
        by_contra hjx
        exact hc ⟨j, hj, hjx⟩
      have hterm : (allMarked {i} Y - allMarked {i} X : ℝ) = 1 := by
        simp [allMarked, hy hi, hn]
      have hsum :
          allMarked {i} Y - allMarked {i} X ≤
            ∑ j ∈ S, (allMarked {j} Y - allMarked {j} X) :=
        Finset.single_le_sum hnonneg hi
      rw [hterm] at hsum
      simpa only [allMarked, if_neg hx, if_pos hy, sub_zero] using hsum
    · simpa only [allMarked, if_neg hx, if_neg hy, sub_self] using
        (Finset.sum_nonneg hnonneg : 0 ≤
          ∑ i ∈ S, (allMarked {i} Y - allMarked {i} X))

/-- The contribution of the all-sites event under a finite weighted law. -/
def weightedMarked (samples : Finset Ω) (mass : Ω → ℝ)
    (marks : Ω → Finset V) (S : Finset V) : ℝ :=
  ∑ ω ∈ samples, mass ω * allMarked S (marks ω)

private theorem weightedMarked_sub (samples : Finset Ω) (mass : Ω → ℝ)
    (X Y : Ω → Finset V) (S : Finset V) :
    weightedMarked samples mass Y S - weightedMarked samples mass X S =
      ∑ ω ∈ samples, mass ω * (allMarked S (Y ω) - allMarked S (X ω)) := by
  simp only [weightedMarked, mul_sub, Finset.sum_sub_distrib]

theorem weightedMarked_sub_le_singletons (samples : Finset Ω) (mass : Ω → ℝ)
    (X Y : Ω → Finset V) (S : Finset V)
    (hmass : ∀ ω ∈ samples, 0 ≤ mass ω)
    (hnest : ∀ ω ∈ samples, X ω ⊆ Y ω) :
    0 ≤ weightedMarked samples mass Y S - weightedMarked samples mass X S ∧
    weightedMarked samples mass Y S - weightedMarked samples mass X S ≤
      ∑ i ∈ S, (weightedMarked samples mass Y {i} - weightedMarked samples mass X {i}) := by
  simp only [weightedMarked_sub]
  constructor
  · exact Finset.sum_nonneg fun ω hω =>
      mul_nonneg (hmass ω hω) (sub_nonneg.mpr (allMarked_le (hnest ω hω)))
  · calc
      (∑ ω ∈ samples, mass ω * (allMarked S (Y ω) - allMarked S (X ω))) ≤
          ∑ ω ∈ samples, mass ω *
            ∑ i ∈ S, (allMarked {i} (Y ω) - allMarked {i} (X ω)) :=
        Finset.sum_le_sum fun ω hω =>
          mul_le_mul_of_nonneg_left
            (allMarked_sub_le_singletons S (X ω) (Y ω) (hnest ω hω)) (hmass ω hω)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]

/-- A monotone coupling bounds the error for all designated sites by
the sum of the errors at their singleton subsets. -/
theorem markFieldSqueeze (samples : Finset Ω) (mass : Ω → ℝ)
    (Xlarge Xsmall : Ω → Finset V) (S : Finset V) (hS : S.Nonempty)
    (pLarge pSmall : Finset V → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hmass : ∀ ω ∈ samples, 0 ≤ mass ω)
    (hnest : ∀ ω ∈ samples, Xlarge ω ⊆ Xsmall ω)
    (hLarge : ∀ U ⊆ S, weightedMarked samples mass Xlarge U = ε ^ U.card * pLarge U)
    (hSmall : ∀ U ⊆ S, weightedMarked samples mass Xsmall U = ε ^ U.card * pSmall U) :
    0 ≤ pSmall S - pLarge S ∧
    pSmall S - pLarge S ≤
      (ε⁻¹) ^ (S.card - 1) * ∑ i ∈ S, (pSmall {i} - pLarge {i}) := by
  obtain ⟨hlo, hup⟩ := weightedMarked_sub_le_singletons samples mass
    Xlarge Xsmall S hmass hnest
  have hsingle :
      (∑ i ∈ S,
        (weightedMarked samples mass Xsmall {i} - weightedMarked samples mass Xlarge {i})) =
        ε * ∑ i ∈ S, (pSmall {i} - pLarge {i}) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hsub : ({i} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hi
    rw [hSmall {i} hsub, hLarge {i} hsub, Finset.card_singleton, pow_one, mul_sub]
  have hrefl : S ⊆ S := fun _ hi => hi
  rw [hLarge S hrefl, hSmall S hrefl, ← mul_sub] at hlo hup
  rw [hsingle] at hup
  constructor
  · apply (mul_le_mul_left (pow_pos hε S.card)).mp
    simpa only [mul_zero] using hlo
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
    have hdiv := (le_div_iff₀ (pow_pos hε (S.card - 1))).2
      (by rwa [mul_comm (pSmall S - pLarge S)] :
        (pSmall S - pLarge S) * ε ^ (S.card - 1) ≤
          ∑ i ∈ S, (pSmall {i} - pLarge {i}))
    simpa only [div_eq_mul_inv, inv_pow, mul_comm] using hdiv

/-- The many-site field inequality given a finite monotone coupling
with prescribed marginals. -/
theorem markFieldSqueeze_of_coupling {A B : Type*} [Fintype A] [Fintype B]
    (m : A → ℝ) (n : B → ℝ) (largeMarks : A → Finset V) (smallMarks : B → Finset V)
    (π : FiniteCoupling m n (fun a b => largeMarks a ⊆ smallMarks b))
    (S : Finset V) (hS : S.Nonempty) (pLarge pSmall : Finset V → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hLarge : ∀ U ⊆ S, weightedMarked Finset.univ m largeMarks U = ε ^ U.card * pLarge U)
    (hSmall : ∀ U ⊆ S, weightedMarked Finset.univ n smallMarks U = ε ^ U.card * pSmall U) :
    0 ≤ pSmall S - pLarge S ∧
    pSmall S - pLarge S ≤
      (ε⁻¹) ^ (S.card - 1) * ∑ i ∈ S, (pSmall {i} - pLarge {i}) := by
  classical
  let mass (ab : A × B) := π.mass ab.1 ab.2
  let samples := (Finset.univ : Finset (A × B)).filter (fun ab => 0 < mass ab)
  let markLarge (ab : A × B) := largeMarks ab.1
  let markSmall (ab : A × B) := smallMarks ab.2
  have hzero (a : A) (b : B) (h : ¬ 0 < π.mass a b) : π.mass a b = 0 :=
    le_antisymm (le_of_not_gt h) (π.mass_nonneg a b)
  have htest (a : A) (b : B) (test : ℝ) :
      (if 0 < π.mass a b then π.mass a b * test else 0) = π.mass a b * test := by
    by_cases h : 0 < π.mass a b
    · simp [h]
    · simp [h, hzero a b h]
  have hleft (U : Finset V) :
      weightedMarked samples mass markLarge U = weightedMarked Finset.univ m largeMarks U := by
    unfold weightedMarked samples
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [mass, markLarge, htest]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, π.left_marginal]
  have hright (U : Finset V) :
      weightedMarked samples mass markSmall U = weightedMarked Finset.univ n smallMarks U := by
    unfold weightedMarked samples
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [mass, markSmall, htest]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul, π.right_marginal]
  refine markFieldSqueeze samples mass markLarge markSmall S hS pLarge pSmall hε
    (fun ab _ => π.mass_nonneg ab.1 ab.2) ?_ ?_ ?_
  · intro ab hab
    exact π.supported ab.1 ab.2 (Finset.mem_filter.mp hab).2
  · intro U hU
    exact (hleft U).trans (hLarge U hU)
  · intro U hU
    exact (hright U).trans (hSmall U hU)

/-- A substituted component factor has a nonnegative constant
coefficient, even when the original field has zero entries. -/
theorem testMarkBase_ge_half (C S : Finset V) (hS : S.Nonempty)
    (t : V → ℝ) (ht : ∀ i ∈ C, 0 ≤ t i) :
    (1 : ℝ) / 2 ≤
      1 + (∑ i ∈ C, t i) - (2 * (S.card : ℝ))⁻¹ * ((C ∩ S).card : ℝ) := by
  have hk : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hsub : C ∩ S ⊆ S := fun _ hi => (Finset.mem_inter.mp hi).2
  have hcard : ((C ∩ S).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcoef : 0 ≤ (2 * (S.card : ℝ))⁻¹ := by positivity
  have hhalf : (2 * (S.card : ℝ))⁻¹ * (S.card : ℝ) = 1 / 2 := by
    field_simp
    ring
  have hproduct := (mul_le_mul_of_nonneg_left hcard hcoef).trans_eq hhalf
  have hsum : 0 ≤ ∑ i ∈ C, t i := Finset.sum_nonneg ht
  linarith

private theorem one_le_hit_sum {S X Y bad : Finset V}
    (hagree : ∀ i ∉ bad, i ∈ X ↔ i ∈ Y)
    (hx : ¬ S ⊆ X) (hy : S ⊆ Y) :
    (1 : ℝ) ≤ ∑ i ∈ bad, if i ∈ S then 1 else 0 := by
  obtain ⟨i, hi, hn⟩ : ∃ i ∈ S, i ∉ X := by
    by_contra hc
    apply hx
    intro j hj
    by_contra hjx
    exact hc ⟨j, hj, hjx⟩
  have hibad : i ∈ bad := by
    by_contra hibad
    exact hn ((hagree i hibad).2 (hy hi))
  calc
    (1 : ℝ) = (if i ∈ S then 1 else 0) := (if_pos hi).symm
    _ ≤ ∑ j ∈ bad, if j ∈ S then 1 else 0 :=
      Finset.single_le_sum (f := fun j => if j ∈ S then (1 : ℝ) else 0)
        (fun j _ => by
          change (0 : ℝ) ≤ if j ∈ S then 1 else 0
          split <;> norm_num) hibad

/-- Charge a disagreement on the all-marked event to a site
of the pattern on which the two configurations can disagree. -/
theorem allMarked_abs_sub_le_hit_sum (S X Y bad : Finset V)
    (hagree : ∀ i ∉ bad, i ∈ X ↔ i ∈ Y) :
    |allMarked S X - allMarked S Y| ≤ ∑ i ∈ bad, if i ∈ S then 1 else 0 := by
  have hnonneg : 0 ≤ ∑ i ∈ bad, if i ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun i _ => by split <;> norm_num
  by_cases hx : S ⊆ X
  · by_cases hy : S ⊆ Y
    · simpa only [allMarked, if_pos hx, if_pos hy, sub_self, abs_zero] using hnonneg
    · simpa [allMarked, hx, hy] using
        one_le_hit_sum (fun i hi => (hagree i hi).symm) hy hx
  · by_cases hy : S ⊆ Y
    · simpa [allMarked, hx, hy] using one_le_hit_sum hagree hx hy
    · simpa only [allMarked, if_neg hx, if_neg hy, sub_self, abs_zero] using hnonneg

/-- If each site is in at most K patterns, the total disagreement
across the patterns is at most K times the number of discrepant sites. -/
theorem boundaryMarkDiscrepancy {A : Type*} (patterns : Finset A)
    (U : A → Finset V) (X Y bad : Finset V) (K : ℕ)
    (hagree : ∀ i ∉ bad, i ∈ X ↔ i ∈ Y)
    (hmultiplicity : ∀ i ∈ bad, (patterns.filter fun a => i ∈ U a).card ≤ K) :
    (∑ a ∈ patterns, |allMarked (U a) X - allMarked (U a) Y|) ≤
      (K : ℝ) * (bad.card : ℝ) := by
  calc
    (∑ a ∈ patterns, |allMarked (U a) X - allMarked (U a) Y|) ≤
        ∑ a ∈ patterns, ∑ i ∈ bad, if i ∈ U a then 1 else 0 :=
      Finset.sum_le_sum fun a _ => allMarked_abs_sub_le_hit_sum (U a) X Y bad hagree
    _ = ∑ i ∈ bad, ((patterns.filter fun a => i ∈ U a).card : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ _ ∈ bad, (K : ℝ) := Finset.sum_le_sum fun i hi => by
      exact_mod_cast hmultiplicity i hi
    _ = (K : ℝ) * (bad.card : ℝ) := by simp [mul_comm]

/-- Summing over the coupled configurations gives the surface-order
bound for a finite family of pattern probabilities. -/
theorem weightedBoundaryMarkDiscrepancy {A : Type*} (patterns : Finset A)
    (U : A → Finset V) (samples : Finset Ω) (mass : Ω → ℝ)
    (X Y bad : Ω → Finset V) (B K : ℕ)
    (hmass : ∀ ω ∈ samples, 0 ≤ mass ω)
    (hagree : ∀ ω ∈ samples, ∀ i ∉ bad ω, i ∈ X ω ↔ i ∈ Y ω)
    (hbad : ∀ ω ∈ samples, (bad ω).card ≤ B)
    (hmultiplicity : ∀ ω ∈ samples, ∀ i ∈ bad ω,
      (patterns.filter fun a => i ∈ U a).card ≤ K) :
    (∑ a ∈ patterns,
      |weightedMarked samples mass X (U a) - weightedMarked samples mass Y (U a)|) ≤
        (K : ℝ) * (B : ℝ) * ∑ ω ∈ samples, mass ω := by
  have hpoint (a : A) :
      |weightedMarked samples mass X (U a) - weightedMarked samples mass Y (U a)| ≤
        ∑ ω ∈ samples, mass ω * |allMarked (U a) (X ω) - allMarked (U a) (Y ω)| := by
    rw [weightedMarked_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro ω hω
    rw [abs_mul, abs_of_nonneg (hmass ω hω)]
  calc
    _ ≤ ∑ a ∈ patterns, ∑ ω ∈ samples,
        mass ω * |allMarked (U a) (X ω) - allMarked (U a) (Y ω)| :=
      Finset.sum_le_sum fun a _ => hpoint a
    _ = ∑ ω ∈ samples, mass ω *
        ∑ a ∈ patterns, |allMarked (U a) (X ω) - allMarked (U a) (Y ω)| := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ ω ∈ samples, mass ω * ((K : ℝ) * (B : ℝ)) := by
      apply Finset.sum_le_sum
      intro ω hω
      apply mul_le_mul_of_nonneg_left _ (hmass ω hω)
      refine (boundaryMarkDiscrepancy patterns U (X ω) (Y ω) (bad ω) K
        (hagree ω hω) (hmultiplicity ω hω)).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbad ω hω) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul]
      exact mul_comm _ _

section TranslatedPatterns

variable [AddCommGroup V]

/-- Translate the designated labels by a lattice shift. -/
def translatedPattern (a : V) (U : Finset V) : Finset V :=
  U.image (a + ·)

@[simp]
theorem translatedPattern_card (a : V) (U : Finset V) :
    (translatedPattern a U).card = U.card :=
  Finset.card_image_of_injective U (fun _ _ h => add_left_cancel h)

/-- Sending a shift to the preimage of a given site gives at most
one shift per vertex of the original pattern. -/
theorem translatedPattern_multiplicity (shifts U : Finset V) (i : V) :
    (shifts.filter fun a => i ∈ translatedPattern a U).card ≤ U.card := by
  refine Finset.card_le_card_of_injOn (fun a => i - a) ?_ ?_
  · intro a ha
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).2
    have hu' : i - a = u := by rw [← heq]; abel
    change i - a ∈ U
    rwa [hu']
  · intro a _ b _ hab
    change i - a = i - b at hab
    calc
      a = i - (i - a) := by abel
      _ = i - (i - b) := by rw [hab]
      _ = b := by abel

/-- The unnormalized spatial boundary estimate for the constant
positive field. To obtain the draft's averaged estimate, use twice the
boundary size for B and divide both sides by the number of box sites. -/
theorem boundaryFieldEstimate
    (shifts U : Finset V) (samples : Finset Ω) (mass : Ω → ℝ)
    (X Y bad : Ω → Finset V) (B : ℕ) {h : ℝ} (hh : 0 < h)
    (q p : V → ℝ)
    (hmass : ∀ ω ∈ samples, 0 ≤ mass ω)
    (hmassSum : ∑ ω ∈ samples, mass ω = 1)
    (hagree : ∀ ω ∈ samples, ∀ i ∉ bad ω, i ∈ X ω ↔ i ∈ Y ω)
    (hbad : ∀ ω ∈ samples, (bad ω).card ≤ B)
    (hX : ∀ a ∈ shifts, weightedMarked samples mass X (translatedPattern a U) = h ^ U.card * q a)
    (hY : ∀ a ∈ shifts, weightedMarked samples mass Y (translatedPattern a U) = h ^ U.card * p a) :
    (∑ a ∈ shifts, |q a - p a|) ≤ (U.card : ℝ) * (B : ℝ) / h ^ U.card := by
  have hpos := pow_pos hh U.card
  apply (le_div_iff₀' hpos).2
  have hbound := weightedBoundaryMarkDiscrepancy shifts (fun a => translatedPattern a U)
    samples mass X Y bad B U.card hmass hagree hbad
    (fun _ _ i _ => translatedPattern_multiplicity shifts U i)
  rw [hmassSum, mul_one] at hbound
  refine le_trans ?_ hbound
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro a ha
  rw [hX a ha, hY a ha, ← mul_sub, abs_mul, abs_of_pos hpos]

end TranslatedPatterns

/-- The affine substitution for the two kinds of marks on one tree. -/
theorem componentFieldSubstitution (C S : Finset V)
    (t z y : V → ℝ) (h ε : ℝ) :
    1 + (∑ i ∈ C, (t i + (if i ∈ S then ε * (z i - 1) else 0) + (h - t i) * y i)) =
      (1 + (∑ i ∈ C, t i) - ε * ((C ∩ S).card : ℝ)) +
        ε * (∑ i ∈ C ∩ S, z i) + ∑ i ∈ C, (h - t i) * y i := by
  have htest : (∑ i ∈ C, if i ∈ S then ε * (z i - 1) else 0) =
      ε * (∑ i ∈ C ∩ S, z i) - ε * ((C ∩ S).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  simp only [Finset.sum_add_distrib, htest]
  ring

/-- A tree can carry at most one test mark. If no mark is specified,
its contribution is the full component factor. -/
def componentMarkContribution (componentFactor : ℝ) (specified : ℕ) (ε : ℝ) : ℝ :=
  match specified with
  | 0 => componentFactor
  | 1 => ε
  | _ + 2 => 0

theorem componentMarkContribution_scale (b ε : ℝ) (k : ℕ) :
    componentMarkContribution b k ε = ε ^ k * componentMarkContribution b k 1 := by
  cases k with
  | zero => simp [componentMarkContribution]
  | succ k => cases k <;> simp [componentMarkContribution]

/-- For a fixed bulk forest, summing the mark choices that contain the
designated tests gives this product over the components. -/
def forestMarkContribution {C : Type*} [DecidableEq C]
    (components : Finset C) (classOf : V → C) (componentFactor : C → ℝ)
    (U : Finset V) (ε : ℝ) : ℝ :=
  ∏ c ∈ components,
    componentMarkContribution (componentFactor c) (U.filter fun i => classOf i = c).card ε

omit [DecidableEq V] in
/-- The exact factor of ε per prescribed test mark on a fixed forest.
With unit test weights this leaves full factors for components missed
by the test set, factors one for components hit once, and zero for
components hit twice. -/
theorem forestMarkContribution_scale {C : Type*} [DecidableEq C]
    (components : Finset C) (classOf : V → C) (componentFactor : C → ℝ)
    (U : Finset V) (ε : ℝ) (hclasses : ∀ i ∈ U, classOf i ∈ components) :
    forestMarkContribution components classOf componentFactor U ε =
      ε ^ U.card * forestMarkContribution components classOf componentFactor U 1 := by
  have hcard :
      U.card = ∑ c ∈ components, (U.filter fun i => classOf i = c).card :=
    Finset.card_eq_sum_card_fiberwise hclasses
  unfold forestMarkContribution
  calc
    _ = ∏ c ∈ components, ε ^ (U.filter fun i => classOf i = c).card *
          componentMarkContribution (componentFactor c) (U.filter fun i => classOf i = c).card 1 :=
      Finset.prod_congr rfl fun c _ => componentMarkContribution_scale (componentFactor c) ε _
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hcard]

omit [DecidableEq V] in
/-- A field of fixed total mass gives a uniformly bounded weight after
the labels are partitioned into bulk components. -/
theorem componentWeightBounds {C : Type*} [DecidableEq C]
    (components : Finset C) (sites : Finset V) (classOf : V → C) (field : V → ℝ)
    (hclasses : ∀ i ∈ sites, classOf i ∈ components) (hfield : ∀ i ∈ sites, 0 ≤ field i) :
    1 ≤ (∏ c ∈ components, (1 + ∑ i ∈ sites.filter (fun i => classOf i = c), field i)) ∧
      (∏ c ∈ components, (1 + ∑ i ∈ sites.filter (fun i => classOf i = c), field i)) ≤
        Real.exp (∑ i ∈ sites, field i) := by
  have hsum (c : C) : 0 ≤ ∑ i ∈ sites.filter (fun i => classOf i = c), field i :=
    Finset.sum_nonneg fun i hi => hfield i (Finset.mem_filter.mp hi).1
  have hfactor (c : C) : 1 ≤ 1 + ∑ i ∈ sites.filter (fun i => classOf i = c), field i := by
    linarith [hsum c]
  constructor
  · calc
      1 = ∏ _ ∈ components, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun c _ => hfactor c)
  calc
    _ ≤ ∏ c ∈ components, Real.exp (∑ i ∈ sites.filter (fun i => classOf i = c), field i) :=
      Finset.prod_le_prod (fun c _ => zero_le_one.trans (hfactor c))
        (fun c _ => by simpa only [add_comm] using
          Real.add_one_le_exp (∑ i ∈ sites.filter (fun i => classOf i = c), field i))
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_fiberwise_of_maps_to hclasses]

end ArborealGas
