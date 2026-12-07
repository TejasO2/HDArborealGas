import ArborealGas.GhostFieldPatterns
import ArborealGas.JointMarkSqueeze

/-! # Comparison of two fields on an actual finite marked forest -/

namespace ArborealGas

open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

private def testLabels (U : Finset V) : Finset (V ⊕ V) := U.map Function.Embedding.inl

private def addedLabels (V : Type) [Fintype V] : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inr

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem testLabels_toLeft (U : Finset V) : (testLabels U).toLeft = U := by
  ext a
  simp [testLabels, Function.Embedding.inl]

omit [Fintype V] [DecidableEq V] in
private theorem testLabels_subset (U : Finset V) (A : Finset (V ⊕ V)) :
    testLabels U ⊆ A ↔ U ⊆ A.toLeft := by
  constructor
  · intro h a ha
    exact Finset.mem_toLeft.mpr (h (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_toLeft.mp (h hb)

private theorem noMarked_addedLabels (A : Finset (V ⊕ V)) :
    noMarked (V := V ⊕ V) (addedLabels V) A = (0 : ℝ) ^ A.toRight.card := by
  have h : A ∩ (addedLabels V) = ∅ ↔ A.toRight = ∅ := by
    simp only [Finset.eq_empty_iff_forall_not_mem, Finset.mem_inter, addedLabels, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.inr_apply, Finset.mem_toRight]
    exact ⟨fun h a ha => h (.inr a) ⟨ha, a, rfl⟩, fun h x hx => by
      obtain ⟨a, rfl⟩ := hx.2
      exact h a hx.1⟩
  by_cases hA : A.toRight = ∅
  · simp [noMarked, h, hA]
  · have hcard : A.toRight.card ≠ 0 := fun hc => hA (Finset.card_eq_zero.mp hc)
    simp [noMarked, h, hA, zero_pow hcard]

private theorem testMarkMoment_one (m : Finset (V ⊕ V) → ℝ) (U : Finset V) :
    testMarkMoment m 1 U = markExpectation m (allMarked (testLabels U)) := by
  simp only [testMarkMoment, markExpectation, allMarked, testLabels_subset, one_pow, mul_one,
    mul_ite, mul_zero]

private theorem testMarkMoment_zero_empty (m : Finset (V ⊕ V) → ℝ) :
    testMarkMoment m 0 ∅ = markExpectation m (noMarked (V := V ⊕ V) (addedLabels V)) := by
  simp only [testMarkMoment, markExpectation, Finset.empty_subset, if_true, noMarked_addedLabels]

private theorem conditionNoMarks_testMarkMoment (m : Finset (V ⊕ V) → ℝ) (U : Finset V) :
    markExpectation (conditionNoMarks (V := V ⊕ V) m (addedLabels V)) (allMarked (testLabels U)) =
      testMarkMoment m 0 U / testMarkMoment m 0 ∅ := by
  rw [testMarkMoment_zero_empty]
  simp only [conditionNoMarks, markExpectation, testMarkMoment, noMarked_addedLabels,
    div_mul_eq_mul_div₀, ← Finset.sum_div, allMarked, testLabels_subset, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  by_cases ha : U ⊆ A.toLeft <;> simp [ha]

private theorem testMarkMoment_jointMarkMass (c : Finset V → ℝ) (b e Δ : V → ℝ)
    (r : ℝ) (U : Finset V) :
    testMarkMoment (jointMarkMass c b e Δ) r U = testMarkMoment (jointMarkCoefficient c b e Δ) r U /
      (∑ T, jointMarkCoefficient c b e Δ T) := by
  unfold testMarkMoment jointMarkMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hT : U ⊆ T.toLeft <;> simp [hT, div_mul_eq_mul_div₀]

/-- Field comparison for distinct unmarked components in the actual
finite weighted ghost law. The increase in each site field is positive. -/
theorem ghostPattern_compact_comparison
    (star : WeightedForestStarStability) (negativeAssociation : StrongRayleighNegativeAssociation)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hwE : ∀ s ∈ H.edgeSet, 0 < w s)
    (t Δ : V → ℝ) (ht : ∀ a, 0 ≤ t a) (hΔ : ∀ a, 0 < Δ a)
    (S : Finset V) (hS : S.Nonempty) (ε : ℝ) (hε : 0 < ε) (heS : ε * S.card ≤ 1) :
    let p := ghostPatternProbability H w (fun a => t a + Δ a)
    let q := ghostPatternProbability H w t
    0 ≤ q S - p S ∧ q S - p S ≤ (ε⁻¹) ^ (S.card - 1) * ∑ i ∈ S, (q {i} - p {i}) := by
  classical
  let e (a : V) := if a ∈ S then ε else 0
  let b (a : V) := t a - e a
  let full (a : V) := t a + Δ a
  let c := ghostMarkMass H w (fun _ => 1)
  let m := jointMarkMass c b e Δ
  let Z := ghostPatternWeight H w (fun _ => 1) ∅
  let K := ghostPatternWeight H w full ∅
  let J := ghostPatternWeight H w t ∅
  have hZ : 0 < Z := ghostPatternWeight_empty_pos H w _ hw (fun _ => zero_le_one)
  have hK : 0 < K := ghostPatternWeight_empty_pos H w full hw (fun a => add_nonneg (ht a) (hΔ a).le)
  have hJ : 0 < J := ghostPatternWeight_empty_pos H w t hw ht
  have he (a : V) : 0 ≤ e a := by
    by_cases h : a ∈ S <;> simp [e, h, hε.le]
  have hb (A : Finset V) : 0 ≤ 1 + ∑ a ∈ A, b a := by
    have hsum : ∑ a ∈ A, e a = ε * ((A ∩ S).card : ℝ) := by
      simp only [e, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    have hle : (∑ a ∈ A, e a) ≤ 1 := by
      rw [hsum]
      have hcard : ((A ∩ S).card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : A ∩ S ⊆ S)
      exact (mul_le_mul_of_nonneg_left hcard hε.le).trans heS
    unfold b
    rw [Finset.sum_sub_distrib]
    linarith [Finset.sum_nonneg (s := A) (fun a _ => ht a)]
  have htotal (a : V) : 0 ≤ b a + e a + Δ a := by
    dsimp [b]
    linarith [ht a, hΔ a]
  obtain ⟨hm, hmass, hstable⟩ := jointGhostMarkMass_probability star H w hw hwE b e Δ he hΔ htotal hb
  have hlarge (U : Finset V) : testMarkMoment (jointMarkCoefficient c b e Δ) 1 U =
      (∏ a ∈ U, e a) * ghostPatternWeight H w full U / Z := by
    rw [jointGhostMarkCoefficient_testPattern]
    simp only [b, sub_add_cancel, mul_one, ← ghostPatternWeight_empty]
    rfl
  have hsmall (U : Finset V) : testMarkMoment (jointMarkCoefficient c b e Δ) 0 U =
      (∏ a ∈ U, e a) * ghostPatternWeight H w t U / Z := by
    rw [jointGhostMarkCoefficient_testPattern]
    simp only [b, sub_add_cancel, mul_zero, add_zero, ← ghostPatternWeight_empty]
    rfl
  have hnorm : (∑ T, jointMarkCoefficient c b e Δ T) = K / Z := by
    simpa only [K, testMarkMoment, Finset.empty_subset, one_pow, mul_one, one_mul, if_true, Finset.prod_empty]
      using hlarge ∅
  have hlarge' (U : Finset V) : markExpectation m (allMarked (testLabels U)) =
      (∏ a ∈ U, e a) * ghostPatternProbability H w full U := by
    rw [← testMarkMoment_one, testMarkMoment_jointMarkMass, hnorm, hlarge]
    unfold ghostPatternProbability
    field_simp [hZ.ne', hK.ne', K]
  have hsmall' (U : Finset V) : markExpectation (conditionNoMarks (V := V ⊕ V) m (addedLabels V))
      (allMarked (testLabels U)) = (∏ a ∈ U, e a) * ghostPatternProbability H w t U := by
    rw [conditionNoMarks_testMarkMoment, testMarkMoment_jointMarkMass, testMarkMoment_jointMarkMass,
      hnorm, hsmall, hsmall, Finset.prod_empty, one_mul]
    unfold ghostPatternProbability
    field_simp [hZ.ne', hK.ne', hJ.ne', J]
  have hnone : 0 < markExpectation m (noMarked (V := V ⊕ V) (addedLabels V)) := by
    rw [← testMarkMoment_zero_empty, testMarkMoment_jointMarkMass, hnorm, hsmall,
      Finset.prod_empty, one_mul]
    exact div_pos (div_pos hJ hZ) (div_pos hK hZ)
  have hd : Disjoint (testLabels S) (addedLabels V) := Finset.disjoint_map_inl_map_inr S Finset.univ
  have hpush (A : Finset (V ⊕ V)) (hA : A ⊆ testLabels S) :
      testLabels A.toLeft = A ∧ A.toLeft ⊆ S ∧ A.toLeft.card = A.card := by
    have hr : A.toRight = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp (hA (Finset.mem_toRight.mp ha))
      exact Sum.noConfusion heq
    have hEq : testLabels A.toLeft = A := by
      simpa only [hr, Finset.disjSum_empty, testLabels] using (Finset.toLeft_disjSum_toRight (u := A))
    have hAs : A.toLeft ⊆ S := by simpa only [testLabels_toLeft] using Finset.toLeft_subset_toLeft hA
    have hc : A.toLeft.card = A.card := by
      simpa only [hr, Finset.card_empty, add_zero] using (Finset.card_toLeft_add_card_toRight (u := A))
    exact ⟨hEq, hAs, hc⟩
  have heprod (U : Finset V) (hU : U ⊆ S) : (∏ a ∈ U, e a) = ε ^ U.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun a ha => if_pos (hU ha)
  have hsqueeze := scaledMarkSqueeze_conditionNoMarks negativeAssociation m hm hmass hstable
    hd (show (testLabels S).Nonempty from by simpa [testLabels] using hS) hnone
    (fun A => ghostPatternProbability H w full A.toLeft)
    (fun A => ghostPatternProbability H w t A.toLeft) hε
    (fun A hA => by
      obtain ⟨hEq, hAs, hcard⟩ := hpush A hA
      rw [← hEq] at ⊢
      rw [hlarge', heprod _ hAs]
      simp only [testLabels_toLeft]
      rw [testLabels, Finset.card_map])
    (fun A hA => by
      obtain ⟨hEq, hAs, hcard⟩ := hpush A hA
      rw [← hEq] at ⊢
      rw [hsmall', heprod _ hAs]
      simp only [testLabels_toLeft]
      rw [testLabels, Finset.card_map])
  have hsingle (a : V) : ({Sum.inl a} : Finset (V ⊕ V)).toLeft = {a} := by ext b; simp
  have hleft : (S.map (Function.Embedding.inl : V ↪ V ⊕ V)).toLeft = S := testLabels_toLeft S
  simpa only [testLabels_toLeft, testLabels, hleft, Finset.card_map, Finset.sum_map,
    Function.Embedding.inl_apply, hsingle, full] using hsqueeze

/-- The fixed choice `ε = 1/(2 |S|)` gives a comparison constant that
depends only on the size of the test set. The empty test is automatic. -/
theorem ghostPattern_compact_comparison_default
    (star : WeightedForestStarStability) (negativeAssociation : StrongRayleighNegativeAssociation)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hwE : ∀ s ∈ H.edgeSet, 0 < w s)
    (t Δ : V → ℝ) (ht : ∀ a, 0 ≤ t a) (hΔ : ∀ a, 0 < Δ a) (S : Finset V) :
    let p := ghostPatternProbability H w (fun a => t a + Δ a)
    let q := ghostPatternProbability H w t
    0 ≤ q S - p S ∧ q S - p S ≤ (2 * (S.card : ℝ)) ^ (S.card - 1) *
      ∑ i ∈ S, (q {i} - p {i}) := by
  by_cases hS : S.Nonempty
  · have hcard : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hε : 0 < (2 * (S.card : ℝ))⁻¹ := inv_pos.mpr (by positivity)
    have heq : (2 * (S.card : ℝ))⁻¹ * (S.card : ℝ) = (1 : ℝ) / 2 := by
      field_simp [hcard.ne']
      ring
    have heS : (2 * (S.card : ℝ))⁻¹ * (S.card : ℝ) ≤ 1 := by rw [heq]; norm_num
    simpa only [inv_inv] using
      ghostPattern_compact_comparison star negativeAssociation H w hw hwE t Δ ht hΔ S hS _ hε heS
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    have htZ := (ghostPatternWeight_empty_pos H w t hw ht).ne'
    have hΔZ := (ghostPatternWeight_empty_pos H w (fun a => t a + Δ a) hw
      (fun a => add_nonneg (ht a) (hΔ a).le)).ne'
    simp only [ghostPatternProbability, div_self htZ, div_self hΔZ, sub_self, le_refl,
      Finset.sum_empty, mul_zero, and_self]

end ArborealGas
