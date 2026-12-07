import ArborealGas.StrongRayleigh
import ArborealGas.InhomogeneousFieldExpansion

/-! # Coefficients of the joint test and added mark polynomial -/

namespace ArborealGas

open Filter
open scoped BigOperators Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Choices 0, 1 and 2 mean an unobserved baseline label, a test label
and an added label, respectively. Only the last two choices are recorded. -/
private def splitMarkLabels (k : V → Fin 3) : Finset (V ⊕ V) :=
  (Finset.univ.filter fun a => k a = 1).disjSum (Finset.univ.filter fun a => k a = 2)

private def splitMarkWeight (A : Finset V) (b e Δ : V → ℝ) (a : V) (k : Fin 3) : ℝ :=
  if a ∈ A then
    if k = 0 then b a else if k = 1 then e a else Δ a
  else if k = 0 then 1 else 0

private def splitMarkVariable (z : V ⊕ V → ℂ) (a : V) (k : Fin 3) : ℂ :=
  if k = 0 then 1 else if k = 1 then z (.inl a) else z (.inr a)

/-- The exact coefficient of a joint mark set after splitting each old
mark into three choices. The baseline parameter can be signed at this stage. -/
noncomputable def jointMarkCoefficient (c : Finset V → ℝ) (b e Δ : V → ℝ)
    (T : Finset (V ⊕ V)) : ℝ :=
  ∑ A, c A * ∑ k : V → Fin 3, if splitMarkLabels k = T then
    ∏ a, splitMarkWeight A b e Δ a (k a) else 0

omit [DecidableEq V] in
private theorem splitMarkLabels_product (z : V ⊕ V → ℂ) (k : V → Fin 3) :
    (∏ t ∈ splitMarkLabels k, z t) = ∏ a, splitMarkVariable z a (k a) := by
  unfold splitMarkLabels
  rw [Finset.prod_disj_sum]
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  generalize k a = j
  fin_cases j <;> simp [splitMarkVariable]

omit [Fintype V] in
private theorem sum_splitMarkWeight (A : Finset V) (b e Δ : V → ℝ)
    (z : V ⊕ V → ℂ) (a : V) :
    (∑ j : Fin 3, (splitMarkWeight A b e Δ a j : ℂ) * splitMarkVariable z a j) =
      if a ∈ A then (b a : ℂ) + e a * z (.inl a) + Δ a * z (.inr a) else 1 := by
  rw [Fin.sum_univ_three]
  by_cases ha : a ∈ A <;> simp [splitMarkWeight, splitMarkVariable, ha]

/-- Expanding the three choices gives exactly the original multiaffine
polynomial evaluated at the sitewise affine combination of the two labels. -/
theorem jointMarkCoefficient_polynomial (c : Finset V → ℝ) (b e Δ : V → ℝ)
    (z : V ⊕ V → ℂ) :
    markGeneratingPolynomial (jointMarkCoefficient c b e Δ) z =
      markGeneratingPolynomial c (fun a => (b a : ℂ) + e a * z (.inl a) + Δ a * z (.inr a)) := by
  classical
  unfold markGeneratingPolynomial jointMarkCoefficient
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_comm]
  calc
    (∑ k : V → Fin 3, ∑ T : Finset (V ⊕ V),
        (c A : ℂ) * ((↑(if splitMarkLabels k = T then
          ∏ a, splitMarkWeight A b e Δ a (k a) else 0) : ℂ) * ∏ t ∈ T, z t)) =
        (c A : ℂ) * ∑ k : V → Fin 3,
          ∏ a, (splitMarkWeight A b e Δ a (k a) : ℂ) * splitMarkVariable z a (k a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hreduce (T : Finset (V ⊕ V)) :
          (c A : ℂ) * ((↑(if splitMarkLabels k = T then
            ∏ a, splitMarkWeight A b e Δ a (k a) else 0) : ℂ) * ∏ t ∈ T, z t) =
          if splitMarkLabels k = T then
            (c A : ℂ) * ((∏ a, (splitMarkWeight A b e Δ a (k a) : ℂ)) * ∏ t ∈ T, z t) else 0 := by
        split <;> push_cast <;> simp_all
      simp only [hreduce, Finset.sum_ite_eq, Finset.mem_univ, if_true, splitMarkLabels_product,
        Finset.prod_mul_distrib]
    _ = _ := by
      rw [← Fintype.prod_sum (fun (a : V) (j : Fin 3) =>
        (splitMarkWeight A b e Δ a j : ℂ) * splitMarkVariable z a j)]
      simp only [sum_splitMarkWeight, Fintype.prod_ite_mem]

/-- If every site carries a strictly positive added weight, the substitutions
lie in the upper half-plane. The constant baseline need only be real. -/
theorem stronglyRayleigh_jointMarkCoefficient (c : Finset V → ℝ) (b e Δ : V → ℝ)
    (hc : StronglyRayleigh c) (he : ∀ a, 0 ≤ e a) (hΔ : ∀ a, 0 < Δ a) :
    StronglyRayleigh (jointMarkCoefficient c b e Δ) := by
  intro z hz
  rw [jointMarkCoefficient_polynomial]
  apply hc
  intro a
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (he a) (hz (.inl a)).le)
    (mul_pos (hΔ a) (hz (.inr a)))

/-- The marked generating polynomial of the unit ghost law is the
actual forest partition polynomial with arbitrary complex ghost weights,
divided by the unit-field partition function. -/
theorem markGeneratingPolynomial_ghostMarkMass_one (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (z : V → ℂ) :
    markGeneratingPolynomial (ghostMarkMass H w (fun _ => 1)) z =
      (∑ G : SimpleGraph (Option V), (ghostForestWeight H w (fun _ => 1) G : ℂ) *
        ∏ a ∈ ghostMarks G, z a) /
        (∑ G : SimpleGraph (Option V), (ghostForestWeight H w (fun _ => 1) G : ℂ)) := by
  classical
  simp only [markGeneratingPolynomial, ghostMarkMass, Complex.ofReal_div, Complex.ofReal_sum,
    div_mul_eq_mul_div₀, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G _
  rw [Finset.sum_ite_eq]
  simp

/-- The coefficients with test and added labels specialize to the
weighted star sum of genuine forests. -/
theorem jointGhostMarkCoefficient_polynomial (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (b e Δ : V → ℝ) (z : V ⊕ V → ℂ) :
    markGeneratingPolynomial (jointMarkCoefficient (ghostMarkMass H w (fun _ => 1)) b e Δ) z =
      (∑ G : SimpleGraph (Option V), (ghostForestWeight H w (fun _ => 1) G : ℂ) *
        ∏ a ∈ ghostMarks G, ((b a : ℂ) + e a * z (.inl a) + Δ a * z (.inr a))) /
        (∑ G : SimpleGraph (Option V), (ghostForestWeight H w (fun _ => 1) G : ℂ)) := by
  rw [jointMarkCoefficient_polynomial, markGeneratingPolynomial_ghostMarkMass_one]

/-- Summing the joint coefficients sets the observed variables to one. -/
theorem sum_jointMarkCoefficient (c : Finset V → ℝ) (b e Δ : V → ℝ) :
    (∑ T, jointMarkCoefficient c b e Δ T) =
      ∑ A, c A * ∏ a ∈ A, (b a + e a + Δ a) := by
  have heq := jointMarkCoefficient_polynomial c b e Δ (fun _ => 1)
  simp only [markGeneratingPolynomial, Finset.prod_const, one_pow, mul_one] at heq
  exact_mod_cast heq

/-- Erasing configurations that carry an added mark amounts to setting
every added variable to zero and keeping the test variables unchanged. -/
theorem jointMarkCoefficient_noAdded_polynomial (c : Finset V → ℝ) (b e Δ : V → ℝ)
    (z : V → ℂ) :
    (∑ T : Finset (V ⊕ V), if T.toRight = ∅ then
      (jointMarkCoefficient c b e Δ T : ℂ) * ∏ a ∈ T.toLeft, z a else 0) =
    markGeneratingPolynomial c (fun a => (b a : ℂ) + e a * z a) := by
  have h := jointMarkCoefficient_polynomial c b e Δ (Sum.elim z (fun _ => 0))
  rw [markGeneratingPolynomial] at h
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const]
  by_cases hp : T.toRight = ∅
  · simp [hp]
  · have hcard : T.toRight.card ≠ 0 := fun hc => hp (Finset.card_eq_zero.mp hc)
    simp [hp, zero_pow hcard]

/-- Divide the coefficients by the partition function of the joint marks. -/
noncomputable def jointMarkMass (c : Finset V → ℝ) (b e Δ : V → ℝ)
    (T : Finset (V ⊕ V)) : ℝ :=
  jointMarkCoefficient c b e Δ T / (∑ U, jointMarkCoefficient c b e Δ U)

theorem sum_jointMarkMass (c : Finset V → ℝ) (b e Δ : V → ℝ)
    (hZ : (∑ T, jointMarkCoefficient c b e Δ T) ≠ 0) :
    (∑ T, jointMarkMass c b e Δ T) = 1 := by
  unfold jointMarkMass
  rw [← Finset.sum_div, div_self hZ]

/-- Normalizing nonzero joint coefficients preserves stability. -/
theorem stronglyRayleigh_jointMarkMass (c : Finset V → ℝ) (b e Δ : V → ℝ)
    (hc : StronglyRayleigh c) (he : ∀ a, 0 ≤ e a) (hΔ : ∀ a, 0 < Δ a)
    (hZ : (∑ T, jointMarkCoefficient c b e Δ T) ≠ 0) :
    StronglyRayleigh (jointMarkMass c b e Δ) := by
  intro z hz
  have hs := stronglyRayleigh_jointMarkCoefficient c b e Δ hc he hΔ z hz
  unfold markGeneratingPolynomial at hs ⊢
  simp only [jointMarkMass, Complex.ofReal_div, div_mul_eq_mul_div₀, ← Finset.sum_div]
  exact div_ne_zero hs (by exact_mod_cast hZ)

/-- A multiaffine polynomial nonnegative on the nonnegative orthant has
nonnegative coefficients. Setting variables outside a test set to zero
leaves its coefficient as the leading term. -/
theorem markCoefficient_nonneg_of_eval_nonneg (c : Finset V → ℝ)
    (hnonneg : ∀ z : V → ℝ, (∀ a, 0 ≤ z a) →
      0 ≤ (markGeneratingPolynomial c (fun a => (z a : ℂ))).re) (T : Finset V) : 0 ≤ c T := by
  classical
  let f (x : ℝ) : ℝ := ∑ A ∈ T.powerset, c A * x ^ (T.card - A.card)
  have hf0 : f 0 = c T := by
    unfold f
    rw [Finset.sum_eq_single T]
    · simp
    · intro A hA hne
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hA, hne⟩)
      rw [zero_pow (Nat.sub_ne_zero_iff_lt.mpr hlt), mul_zero]
    · exact fun hn => (hn (Finset.mem_powerset.mpr Finset.Subset.rfl)).elim
  have hfCont : Continuous f := continuous_finset_sum _ fun A _ =>
    continuous_const.mul (continuous_id.pow _)
  have hfPos (x : ℝ) (hx : 0 < x) : 0 ≤ f x := by
    let zz (a : V) : ℝ := if a ∈ T then x⁻¹ else 0
    have hzz : ∀ a, 0 ≤ zz a := fun a => by
      by_cases ha : a ∈ T <;> simp [zz, ha, inv_nonneg.mpr hx.le]
    have hp := hnonneg zz hzz
    have hcast : (markGeneratingPolynomial c (fun a => (zz a : ℂ))).re =
        ∑ A, c A * ∏ a ∈ A, zz a := by
      have hh : markGeneratingPolynomial c (fun a => (zz a : ℂ)) =
          ((∑ A, c A * ∏ a ∈ A, zz a : ℝ) : ℂ) := by
        simp only [markGeneratingPolynomial, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_prod]
      exact (congrArg Complex.re hh).trans (Complex.ofReal_re _)
    rw [hcast] at hp
    have heq : f x = x ^ T.card * ∑ A, c A * ∏ a ∈ A, zz a := by
      unfold f
      rw [Finset.mul_sum]
      simp only [zz, Finset.prod_ite_zero, Finset.prod_const]
      have he (A : Finset V) : x ^ T.card * (c A * (if ∀ i ∈ A, i ∈ T then x⁻¹ ^ A.card else 0)) =
          if A ⊆ T then c A * x ^ (T.card - A.card) else 0 := by
        by_cases hA : A ⊆ T
        · have hAA : ∀ i ∈ A, i ∈ T := fun _ hi => hA hi
          rw [if_pos hA, if_pos hAA, pow_sub₀ x hx.ne' (Finset.card_le_card hA), inv_pow]
          ring
        · have hAA : ¬ (∀ i ∈ A, i ∈ T) := fun h => hA (fun _ hi => h _ hi)
          simp only [if_neg hA, if_neg hAA, mul_zero]
      simp_rw [he]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext A; simp) (fun _ _ => rfl)
    rw [heq]
    exact mul_nonneg (pow_nonneg hx.le _) hp
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  rw [← hf0]
  exact ge_of_tendsto' (hfCont.continuousAt.tendsto.comp ht) fun n => hfPos _ (by positivity)

private noncomputable def ghostGraphEquiv : SimpleGraph (Option V) ≃ SimpleGraph V × Finset V where
  toFun G := (torusBulk G, ghostMarks G)
  invFun p := setGhostMarks p.1 p.2
  left_inv := setGhostMarks_bulk_marks
  right_inv p := Prod.ext (bulk_setGhostMarks p.1 p.2) (ghostMarks_setGhostMarks p.1 p.2)

omit [Fintype V] [DecidableEq V] in
private theorem ghostForest_acyclic_iff_markDistinct (G : SimpleGraph V) (M : Finset V)
    (hG : G.IsAcyclic) : (setGhostMarks G M).IsAcyclic ↔
      Set.InjOn G.connectedComponentMk (↑M : Set V) := by
  constructor
  · intro h a ha b hb hab
    exact torusGhostMark_unique h (SimpleGraph.ConnectedComponent.eq.mp hab)
      ((adj_setGhostMarks G M a).mpr ha) ((adj_setGhostMarks G M b).mpr hb)
  · intro h
    apply isAcyclic_setGhostMarks G M hG
    intro a b ha hb hab
    exact h ha hb (SimpleGraph.ConnectedComponent.eq.mpr hab)

private theorem ghostForestWeight_one_nonneg (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ s, 0 ≤ w s) (G : SimpleGraph (Option V)) :
    0 ≤ ghostForestWeight H w (fun _ => 1) G := by
  classical
  unfold ghostForestWeight
  split
  · simp only [Finset.prod_const, one_pow, mul_one]
    exact Finset.prod_nonneg fun _ _ => hw _
  · exact le_rfl

/-- Signed ghost activities give a nonnegative real evaluation whenever
the total of their negative parts is at most one. For each bulk forest,
summation over its ghost edges is a product of nonnegative class factors. -/
theorem ghostPolynomial_re_nonneg_of_component_weights (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ s, 0 ≤ w s) (z : V → ℝ)
    (hz : ∀ S : Finset V, 0 ≤ 1 + ∑ a ∈ S, z a) :
    0 ≤ (markGeneratingPolynomial (ghostMarkMass H w (fun _ => 1))
      (fun a => (z a : ℂ))).re := by
  classical
  rw [markGeneratingPolynomial_ghostMarkMass_one]
  have heq : (∑ G : SimpleGraph (Option V), (ghostForestWeight H w (fun _ => 1) G : ℂ) *
        ∏ a ∈ ghostMarks G, (z a : ℂ)) /
        (∑ G : SimpleGraph (Option V), (ghostForestWeight H w (fun _ => 1) G : ℂ)) =
      (((∑ G : SimpleGraph (Option V), ghostForestWeight H w (fun _ => 1) G *
        ∏ a ∈ ghostMarks G, z a) /
        (∑ G : SimpleGraph (Option V), ghostForestWeight H w (fun _ => 1) G) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [heq, Complex.ofReal_re]
  apply div_nonneg _ (Finset.sum_nonneg fun G _ => ghostForestWeight_one_nonneg H w hw G)
  rw [← (ghostGraphEquiv (V := V)).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro G _
  change 0 ≤ ∑ M, ghostForestWeight H w (fun _ => 1) (setGhostMarks G M) *
    ∏ a ∈ ghostMarks (setGhostMarks G M), z a
  by_cases hG : G ≤ H ∧ G.IsAcyclic
  · have he (M : Finset V) : ghostForestWeight H w (fun _ => 1) (setGhostMarks G M) *
        (∏ a ∈ ghostMarks (setGhostMarks G M), z a) = (∏ s ∈ G.edgeFinset, w s) *
          (if Set.InjOn G.connectedComponentMk (↑M : Set V) then ∏ a ∈ M, z a else 0) := by
      simp only [ghostForestWeight, bulk_setGhostMarks, ghostMarks_setGhostMarks,
        ghostForest_acyclic_iff_markDistinct G M hG.2, hG.1, true_and,
        Finset.prod_const, one_pow, mul_one]
      split_ifs <;> simp
    simp only [he, ← Finset.mul_sum, ← Finset.powerset_univ]
    rw [sum_distinct_weighted_marks_eq_weightedClassFieldWeight]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => hw _)
      (Finset.prod_nonneg fun _ _ => hz _)
  · have hzero (M : Finset V) : ¬ (G ≤ H ∧ (setGhostMarks G M).IsAcyclic) := by
      intro h
      apply hG
      let emb := bulkEmbedding (setGhostMarks G M)
      exact ⟨h.1, fun _ p hp => h.2 (p.map emb.toHom) (hp.map emb.injective)⟩
    simp [ghostForestWeight, hzero]

/-- Nonnegative test and added activities preserve the lower bound on
all class factors after affine substitution, even if the baseline has
some negative entries. Hence all joint coefficients are nonnegative. -/
theorem jointGhostMarkCoefficient_nonneg (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ s, 0 ≤ w s) (b e Δ : V → ℝ) (he : ∀ a, 0 ≤ e a) (hΔ : ∀ a, 0 ≤ Δ a)
    (hb : ∀ S : Finset V, 0 ≤ 1 + ∑ a ∈ S, b a) (T : Finset (V ⊕ V)) :
    0 ≤ jointMarkCoefficient (ghostMarkMass H w (fun _ => 1)) b e Δ T := by
  apply markCoefficient_nonneg_of_eval_nonneg
  intro z hz
  rw [jointMarkCoefficient_polynomial]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply ghostPolynomial_re_nonneg_of_component_weights H w hw
  intro S
  refine (hb S).trans (add_le_add_left (Finset.sum_le_sum fun a _ => ?_) 1)
  linarith [mul_nonneg (he a) (hz (.inl a)), mul_nonneg (hΔ a) (hz (.inr a))]

private theorem ghostMarkMass_one_nonneg (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ s, 0 ≤ w s) (A : Finset V) : 0 ≤ ghostMarkMass H w (fun _ => 1) A := by
  unfold ghostMarkMass
  exact div_nonneg (Finset.sum_nonneg fun G _ => ghostForestWeight_one_nonneg H w hw G)
    (Finset.sum_nonneg fun G _ => ghostForestWeight_one_nonneg H w hw G)

private theorem ghostMarkMass_one_empty_pos (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ s, 0 ≤ w s) : 0 < ghostMarkMass H w (fun _ => 1) ∅ := by
  classical
  let wg := ghostForestWeight H w (fun _ => 1)
  have hbot : wg (⊥ : SimpleGraph (Option V)) = 1 := by
    have hbulk : torusBulk (⊥ : SimpleGraph (Option V)) = ⊥ := rfl
    have he : (torusBulk (⊥ : SimpleGraph (Option V))).edgeFinset = ∅ := by
      ext s
      simp only [SimpleGraph.mem_edgeFinset, hbulk, SimpleGraph.edgeSet_bot,
        Set.mem_empty_iff_false, Finset.not_mem_empty]
    simp [wg, ghostForestWeight, ghostMarks]
    simp only [he, Finset.prod_empty]
    rw [hbulk, if_pos bot_le]
  have hp (S : Finset (SimpleGraph (Option V))) (hs : ⊥ ∈ S) : 0 < ∑ G ∈ S, wg G := by
    have hh := Finset.single_le_sum (f := wg) (fun G _ => ghostForestWeight_one_nonneg H w hw G) hs
    rw [hbot] at hh
    exact zero_lt_one.trans_le hh
  unfold ghostMarkMass
  exact div_pos (hp _ (by simp [ghostMarks])) (hp _ (Finset.mem_univ _))

/-- The normalized two-label law of the actual weighted ghost forests is
a strongly Rayleigh probability law under the indicated field bounds. -/
theorem jointGhostMarkMass_probability (starStability : WeightedForestStarStability) {V : Type}
    [Fintype V] [DecidableEq V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hwE : ∀ s ∈ H.edgeSet, 0 < w s) (b e Δ : V → ℝ)
    (he : ∀ a, 0 ≤ e a) (hΔ : ∀ a, 0 < Δ a) (hfull : ∀ a, 0 ≤ b a + e a + Δ a)
    (hb : ∀ S : Finset V, 0 ≤ 1 + ∑ a ∈ S, b a) :
    let m := jointMarkMass (ghostMarkMass H w (fun _ => 1)) b e Δ
    (∀ T, 0 ≤ m T) ∧ (∑ T, m T) = 1 ∧ StronglyRayleigh m := by
  let c := ghostMarkMass H w (fun _ => 1)
  have hZ : 0 < ∑ T, jointMarkCoefficient c b e Δ T := by
    rw [sum_jointMarkCoefficient]
    have hp := Finset.single_le_sum
      (f := fun A : Finset V => c A * ∏ a ∈ A, (b a + e a + Δ a))
      (fun A _ => mul_nonneg (ghostMarkMass_one_nonneg H w hw A)
        (Finset.prod_nonneg fun a _ => hfull a)) (Finset.mem_univ ∅)
    simp only [Finset.prod_empty, mul_one] at hp
    exact (ghostMarkMass_one_empty_pos H w hw).trans_le hp
  exact ⟨fun T => div_nonneg (jointGhostMarkCoefficient_nonneg H w hw b e Δ he
    (fun a => (hΔ a).le) hb T) hZ.le, sum_jointMarkMass c b e Δ hZ.ne',
    stronglyRayleigh_jointMarkMass c b e Δ (starStability V H w (fun _ => 1) hwE
      (fun _ => zero_lt_one)) he hΔ hZ.ne'⟩

/-- Summing the weighted variables of parallel ghost-edge labels
preserves nonvanishing. Every bulk vertex has at least one such label. -/
theorem ghostForestPolynomial_parallel_labels_ne_zero (starStability : WeightedForestStarStability)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (hwE : ∀ s ∈ H.edgeSet, 0 < w s) {L : Type*} (labels : Finset L) (endpoint : L → V)
    (hsurj : ∀ v, ∃ l ∈ labels, endpoint l = v) (weight : L → ℝ) (z : L → ℂ)
    (hweight : ∀ l ∈ labels, 0 < weight l) (hz : ∀ l ∈ labels, 0 < (z l).im) :
    (∑ G : SimpleGraph (Option V), (ghostForestWeight H w (fun _ => 1) G : ℂ) *
      ∏ a ∈ ghostMarks G, ∑ l ∈ labels.filter (fun l => endpoint l = a), (weight l : ℂ) * z l) ≠ 0 := by
  let y (v : V) : ℂ := ∑ l ∈ labels.filter (fun l => endpoint l = v), (weight l : ℂ) * z l
  have hy (v : V) : 0 < (y v).im := by
    have hmap : (y v).im = ∑ l ∈ labels.filter (fun l => endpoint l = v), weight l * (z l).im := by
      simp [y, Complex.im_sum, Complex.mul_im]
    rw [hmap]
    obtain ⟨l, hl, hle⟩ := hsurj v
    have hne : (labels.filter (fun l => endpoint l = v)).Nonempty :=
      ⟨l, Finset.mem_filter.mpr ⟨hl, hle⟩⟩
    exact Finset.sum_pos (fun k hk => mul_pos (hweight k (Finset.mem_filter.mp hk).1)
      (hz k (Finset.mem_filter.mp hk).1)) hne
  have h := starStability V H w (fun _ => 1) hwE (fun _ => zero_lt_one) y hy
  rw [markGeneratingPolynomial_ghostMarkMass_one] at h
  intro hzero
  apply h
  simp only [show (∑ G : SimpleGraph (Option V), (ghostForestWeight H w (fun _ => 1) G : ℂ) *
    ∏ a ∈ ghostMarks G, y a) = 0 from hzero, zero_div]

end ArborealGas
