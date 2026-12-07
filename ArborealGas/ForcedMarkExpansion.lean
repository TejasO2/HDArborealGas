import ArborealGas.InhomogeneousFieldExpansion
import ArborealGas.BoundaryPinWeights

/-! Split a product of component factors into contributions from tested and free marks. -/

namespace ArborealGas

open scoped BigOperators

/-- The remaining permissible labels after forcing one mark in every
class represented in the test set. -/
def remainingMarkSites {A X : Type*} [DecidableEq X] (V U : Finset A) (cls : A → X) :
    Finset A :=
  V.filter (fun x => cls x ∉ U.image cls)

/-- The expansion of the field weight with a prescribed subset of distinct marks. -/
theorem sum_distinct_weighted_marks_containing {A X : Type*} [DecidableEq A] [DecidableEq X]
    (V U : Finset A) (hUV : U ⊆ V) (cls : A → X) (t : A → ℝ) :
    (∑ M ∈ V.powerset, if U ⊆ M ∧ (↑M : Set A).InjOn cls then ∏ a ∈ M, t a else 0) =
      if (↑U : Set A).InjOn cls then
        (∏ a ∈ U, t a) * weightedClassFieldWeight (remainingMarkSites V U cls) cls t else 0 := by
  classical
  by_cases hU : (↑U : Set A).InjOn cls
  · rw [if_pos hU]
    have hpre (M : Finset A) :
        (if U ⊆ M ∧ (↑M : Set A).InjOn cls then ∏ a ∈ M, t a else 0) =
          if U ⊆ M then
            (if (↑M : Set A).InjOn cls then ∏ a ∈ M, t a else 0) * (1 : ℝ) else 0 := by
      by_cases hM : U ⊆ M <;> simp [hM]
    simp_rw [hpre]
    rw [sum_powerset_pinned V U hUV
      (fun M => if (↑M : Set A).InjOn cls then ∏ a ∈ M, t a else 0) (fun _ => 1)]
    simp only [mul_one, ← sum_distinct_weighted_marks_eq_weightedClassFieldWeight]
    let W := remainingMarkSites V U cls
    have hrest : W ⊆ V \ U := by
      intro i hi
      have h := Finset.mem_filter.mp hi
      exact Finset.mem_sdiff.mpr ⟨h.1, fun hU' => h.2 (Finset.mem_image_of_mem _ hU')⟩
    have hvalid (M : Finset A) (hM : M ⊆ V \ U) :
        (↑(U ∪ M) : Set A).InjOn cls ↔ M ⊆ W ∧ (↑M : Set A).InjOn cls := by
      have hdis : Disjoint U M := Finset.disjoint_left.mpr
        fun i hiU hiM => (Finset.mem_sdiff.mp (hM hiM)).2 hiU
      constructor
      · intro h
        refine ⟨?_, h.mono (fun x hx => Finset.mem_union_right _ hx)⟩
        intro x hx
        refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hM hx)).1, ?_⟩
        rintro hImg
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hImg
        have hux := h (Finset.mem_union_left _ hu) (Finset.mem_union_right _ hx) heq
        exact (Finset.disjoint_left.mp hdis) hu (hux.symm ▸ hx)
      · rintro ⟨hW,h⟩ x hx y hy hxy
        rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
        · exact hU hx hy hxy
        · exact ((Finset.mem_filter.mp (hW hy)).2 (Finset.mem_image.mpr ⟨x,hx,hxy⟩)).elim
        · exact ((Finset.mem_filter.mp (hW hx)).2 (Finset.mem_image.mpr ⟨y,hy,hxy.symm⟩)).elim
        · exact h hx hy hxy
    rw [Finset.mul_sum]
    trans ∑ M ∈ ((V \ U).powerset).filter (fun M => M ⊆ W),
      (∏ a ∈ U, t a) * (if (↑M : Set A).InjOn cls then ∏ a ∈ M, t a else 0)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M hM => ?_
      have hM' := Finset.mem_powerset.mp hM
      have hd : Disjoint U M := Finset.disjoint_left.mpr
        fun i hiU hiM => (Finset.mem_sdiff.mp (hM' hiM)).2 hiU
      simp only [hvalid M hM', Finset.prod_union hd]
      by_cases h1 : M ⊆ W <;> by_cases h2 : (↑M : Set A).InjOn cls <;> simp [h1,h2]
    · have hf : ((V \ U).powerset).filter (fun M => M ⊆ W) = W.powerset := by
        ext M
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans hrest,h⟩⟩
      rw [hf]
  · rw [if_neg hU]
    apply Finset.sum_eq_zero
    intro M _
    exact if_neg (fun hs => hU (hs.2.mono hs.1))

/-- The factors removed by the test marks are exactly the factors of the
distinct classes represented in the test set. -/
theorem weightedClassFieldWeight_remaining_eq {A X : Type*} [DecidableEq A] [DecidableEq X]
    (V U : Finset A) (hUV : U ⊆ V) (cls : A → X) (t : A → ℝ)
    (ht : ∀ x ∈ V, 0 ≤ t x) (hU : (↑U : Set A).InjOn cls) :
    weightedClassFieldWeight (remainingMarkSites V U cls) cls t =
      weightedClassFieldWeight V cls t *
        ∏ a ∈ U, (1 + ∑ i ∈ V.filter (fun x => cls x = cls a), t i)⁻¹ := by
  classical
  let W := remainingMarkSites V U cls
  let gain (c : X) := 1 + ∑ i ∈ V.filter (fun x => cls x = c), t i
  have hdis : Disjoint (U.image cls) (W.image cls) := by
    apply Finset.disjoint_left.mpr
    intro c hc hd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    exact (Finset.mem_filter.mp ha).2 hc
  have hpart : U.image cls ∪ W.image cls = V.image cls := by
    ext c
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_image.mp h with ⟨a,ha,rfl⟩
        exact Finset.mem_image_of_mem cls (hUV ha)
      · rcases Finset.mem_image.mp h with ⟨a,ha,rfl⟩
        exact Finset.mem_image_of_mem cls (Finset.mem_filter.mp ha).1
    · rintro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      by_cases ha' : cls a ∈ U.image cls
      · exact Finset.mem_union_left _ ha'
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem cls (Finset.mem_filter.mpr ⟨ha,ha'⟩))
  have hgain (c : X) (hc : c ∈ W.image cls) :
      (W.filter (fun x => cls x = c)) = V.filter (fun x => cls x = c) := by
    ext x
    have hn : c ∉ U.image cls := fun h => Finset.disjoint_left.mp hdis h hc
    simp only [W, remainingMarkSites, Finset.mem_filter, and_assoc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, h.2.symm ▸ hn, h.2⟩⟩
  have hW : weightedClassFieldWeight W cls t = ∏ c ∈ W.image cls, gain c := by
    unfold weightedClassFieldWeight gain
    exact Finset.prod_congr rfl (fun c hc => by rw [hgain c hc])
  have hU' : (∏ a ∈ U, (gain (cls a))⁻¹) = (∏ c ∈ U.image cls, gain c)⁻¹ := by
    calc
      _ = ∏ c ∈ U.image cls, (gain c)⁻¹ :=
        (Finset.prod_image (g := cls) (f := fun c => (gain c)⁻¹) hU).symm
      _ = _ := Finset.prod_inv_distrib
  have hp : (∏ c ∈ U.image cls, gain c) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun c _ => ?_
    exact (zero_lt_one.trans_le
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ hi => ht _ (Finset.mem_filter.mp hi).1))).ne'
  change weightedClassFieldWeight W cls t =
    (∏ c ∈ V.image cls, gain c) * ∏ a ∈ U, (gain (cls a))⁻¹
  rw [hW, hU', ← hpart, Finset.prod_union hdis, mul_comm (∏ c ∈ U.image cls, gain c),
    mul_assoc, mul_inv_cancel₀ hp, mul_one]

end ArborealGas
