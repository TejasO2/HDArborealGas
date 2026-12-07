import ArborealGas.StrongRayleigh
import ArborealGas.BoundaryCoupling

/-! # Stochastic covering and one forced mark

The literature input is stated on the conditional laws of all
unfixed coordinates. The mixture that turns a random bit into a
forced mark is proved from that input.
-/

namespace ArborealGas

open scoped BigOperators

section MarkLaws

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total mass of an event on the finite mark space. -/
noncomputable def markEventWeight (m : Finset V → ℝ) (event : Finset V → Prop) : ℝ := by
  classical
  exact ∑ X, if event X then m X else 0

/-- The law of an observation conditional on a finite event. -/
noncomputable def markObservedConditional (m : Finset V → ℝ) (event : Finset V → Prop)
    (observe : Finset V → Finset V) (A : Finset V) : ℝ :=
  markEventWeight m (fun X => event X ∧ observe X = A) / markEventWeight m event

omit [DecidableEq V] in
theorem markEventWeight_nonneg (m : Finset V → ℝ) (hm : ∀ X, 0 ≤ m X)
    (event : Finset V → Prop) : 0 ≤ markEventWeight m event := by
  classical
  unfold markEventWeight
  exact Finset.sum_nonneg fun X _ => by split <;> simp [hm]

omit [DecidableEq V] in
private theorem mass_le_markEventWeight (m : Finset V → ℝ) (hm : ∀ X, 0 ≤ m X)
    (event : Finset V → Prop) (X : Finset V) (hX : event X) : m X ≤ markEventWeight m event := by
  classical
  unfold markEventWeight
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Finset V)))
      (f := fun Y => if event Y then m Y else 0)
      (fun Y _ => by by_cases he : event Y <;> simp [hm, he]) (Finset.mem_univ X)
  simpa only [if_pos hX] using h

omit [DecidableEq V] in
theorem markObservedConditional_nonneg (m : Finset V → ℝ) (hm : ∀ X, 0 ≤ m X)
    (event : Finset V → Prop) (observe : Finset V → Finset V) (A : Finset V) :
    0 ≤ markObservedConditional m event observe A :=
  div_nonneg (markEventWeight_nonneg m hm _) (markEventWeight_nonneg m hm _)

/-- The weight of a specified assignment `P` on the pinned coordinates `D`. -/
noncomputable def markPinWeight (m : Finset V → ℝ) (D P : Finset V) : ℝ :=
  markEventWeight m (fun X => X ∩ D = P)

/-- The conditional mark law on the complement of the pinned coordinates.
It is represented on the original finite ground set by leaving the pinned coordinates absent. -/
noncomputable def markPinRemainderMass (m : Finset V → ℝ) (D P : Finset V) : Finset V → ℝ :=
  markObservedConditional m (fun X => X ∩ D = P) (fun X => X \ D)

/-- The larger remainder contains the smaller one and can have one additional mark. -/
def MarksCover (A B : Finset V) : Prop := B ⊆ A ∧ (A \ B).card ≤ 1

theorem marksCover_refl : Reflexive (MarksCover (V := V)) := by
  intro A
  simp [MarksCover]

end MarkLaws

/-- Pemantle–Peres, Proposition 2.2, restricted to strongly Rayleigh laws.
Both conditioning events have positive probability. The assignments differ
by one bit and the coupled configurations are on their common complement. -/
def StrongRayleighStochasticCovering : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : Finset V → ℝ),
    (∀ A, 0 ≤ m A) → (∑ A, m A) = 1 → StronglyRayleigh m →
    ∀ D P Q : Finset V, P ⊆ D → Q ⊆ D → P ⊆ Q → Q.card = P.card + 1 →
      0 < markPinWeight m D P → 0 < markPinWeight m D Q →
      Nonempty (FiniteCoupling (markPinRemainderMass m D P) (markPinRemainderMass m D Q)
        MarksCover)

section OnePin

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem markEventWeight_split (m : Finset V → ℝ) (e e₀ e₁ : Finset V → Prop)
    (hs : ∀ X, e X ↔ e₀ X ∨ e₁ X) (hd : ∀ X, e₀ X → ¬ e₁ X) :
    markEventWeight m e = markEventWeight m e₀ + markEventWeight m e₁ := by
  classical
  unfold markEventWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases h₀ : e₀ X
  · simp [hs, h₀, hd X h₀]
  · by_cases h₁ : e₁ X <;> simp [hs, h₀, h₁]

omit [Fintype V] in
private theorem pinEvent_split (D U : Finset V) (i : V) (hU : U ⊆ D) (hiD : i ∉ D)
    (X : Finset V) :
    X ∩ D = U ↔ X ∩ insert i D = U ∨ X ∩ insert i D = insert i U := by
  have hiU : i ∉ U := fun hi => hiD (hU hi)
  constructor
  · intro hX
    by_cases hiX : i ∈ X
    · right
      ext j
      by_cases hj : j = i
      · subst j
        simp [hiX]
      · simpa [hj] using (Finset.ext_iff.mp hX j)
    · left
      ext j
      by_cases hj : j = i
      · subst j
        simp [hiX, hiU]
      · simpa [hj] using (Finset.ext_iff.mp hX j)
  · intro hX
    have hD : (X ∩ insert i D) ∩ D = X ∩ D := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (Finset.subset_insert i D)]
    rw [← hD]
    rcases hX with hX | hX
    · rw [hX, Finset.inter_eq_left.mpr hU]
    · rw [hX]
      ext j
      by_cases hj : j = i
      · subst j
        simp [hiD, hiU]
      · simp only [Finset.mem_inter, Finset.mem_insert, hj, false_or]
        exact and_iff_left_of_imp (fun hj => hU hj)

omit [Fintype V] in
private theorem pinEvent_disjoint (D U : Finset V) (i : V) (hiU : i ∉ U) (X : Finset V)
    (h₀ : X ∩ insert i D = U) (h₁ : X ∩ insert i D = insert i U) : False := by
  have hh := h₀.symm.trans h₁
  apply hiU
  rw [hh]
  exact Finset.mem_insert_self i U

/-- The effect of forcing one additional pin on the other coordinates.
The previous conditional law is projected to those same coordinates. -/
theorem forceMarkPin (cover : StrongRayleighStochasticCovering) {V : Type}
    [Fintype V] [DecidableEq V] (m : Finset V → ℝ)
    (hm : ∀ X, 0 ≤ m X) (htotal : ∑ X, m X = 1) (hstable : StronglyRayleigh m)
    (D U : Finset V) (i : V) (hU : U ⊆ D) (hiD : i ∉ D)
    (h₀ : 0 < markPinWeight m (insert i D) U)
    (h₁ : 0 < markPinWeight m (insert i D) (insert i U)) :
    Nonempty (FiniteCoupling
      (markObservedConditional m (fun X => X ∩ D = U) (fun X => X \ insert i D))
      (markPinRemainderMass m (insert i D) (insert i U)) MarksCover) := by
  have hiU : i ∉ U := fun h => hiD (hU h)
  obtain ⟨coupling⟩ := cover V m hm htotal hstable (insert i D) U (insert i U)
    (hU.trans (Finset.subset_insert i D))
    (Finset.insert_subset_insert i hU) (Finset.subset_insert i U)
    (Finset.card_insert_of_not_mem hiU) h₀ h₁
  let e₀ (X : Finset V) := X ∩ insert i D = U
  let e₁ (X : Finset V) := X ∩ insert i D = insert i U
  let e (X : Finset V) := X ∩ D = U
  let observe (X : Finset V) := X \ insert i D
  have hsplit := pinEvent_split D U i hU hiD
  have hdisj := pinEvent_disjoint D U i hiU
  let r₀ := markEventWeight m e₀
  let r₁ := markEventWeight m e₁
  let p := r₁ / (r₀ + r₁)
  have hr₀ : 0 < r₀ := h₀
  have hr₁ : 0 < r₁ := h₁
  have hr : 0 < r₀ + r₁ := add_pos hr₀ hr₁
  have hp : 0 ≤ p := (div_pos hr₁ hr).le
  have hp' : p ≤ 1 := (div_le_one hr).mpr (by linarith)
  let π := FiniteCoupling.forceOne (markObservedConditional_nonneg m hm e₁ observe)
    marksCover_refl p hp hp' coupling
  have hmixed : (fun A => p * markObservedConditional m e₁ observe A +
      (1 - p) * markObservedConditional m e₀ observe A) =
      markObservedConditional m e observe := by
    funext A
    have hr_event : markEventWeight m e = r₀ + r₁ := markEventWeight_split m e e₀ e₁ hsplit hdisj
    have hr_observed : markEventWeight m (fun X => e X ∧ observe X = A) =
        markEventWeight m (fun X => e₀ X ∧ observe X = A) +
          markEventWeight m (fun X => e₁ X ∧ observe X = A) := by
      apply markEventWeight_split
      · intro X
        change (X ∩ D = U ∧ observe X = A) ↔
          (X ∩ insert i D = U ∧ observe X = A) ∨
          (X ∩ insert i D = insert i U ∧ observe X = A)
        rw [hsplit X, or_and_right]
      · exact fun X hx hy => hdisj X hx.1 hy.1
    unfold markObservedConditional
    rw [hr_event, hr_observed]
    change r₁ / (r₀ + r₁) * (_ / r₁) + (1 - r₁ / (r₀ + r₁)) * (_ / r₀) = _
    field_simp [hr.ne', hr₀.ne', hr₁.ne']
    ring
  exact ⟨cast (congrArg (fun q => FiniteCoupling q _ MarksCover) hmixed) π⟩

/-- A pin with positive mass can be forced even if its complementary
event has zero mass. In the latter case the two observed laws coincide. -/
theorem forcePositiveMarkPin (cover : StrongRayleighStochasticCovering) {V : Type}
    [Fintype V] [DecidableEq V] (m : Finset V → ℝ)
    (hm : ∀ X, 0 ≤ m X) (htotal : ∑ X, m X = 1) (hstable : StronglyRayleigh m)
    (D U : Finset V) (i : V) (hU : U ⊆ D) (hiD : i ∉ D)
    (h₁ : 0 < markPinWeight m (insert i D) (insert i U)) :
    Nonempty (FiniteCoupling
      (markObservedConditional m (fun X => X ∩ D = U) (fun X => X \ insert i D))
      (markPinRemainderMass m (insert i D) (insert i U)) MarksCover) := by
  classical
  by_cases h₀ : 0 < markPinWeight m (insert i D) U
  · exact forceMarkPin cover m hm htotal hstable D U i hU hiD h₀ h₁
  let e₀ (X : Finset V) := X ∩ insert i D = U
  let e₁ (X : Finset V) := X ∩ insert i D = insert i U
  let e (X : Finset V) := X ∩ D = U
  let observe (X : Finset V) := X \ insert i D
  have hzero : markEventWeight m e₀ = 0 :=
    le_antisymm (le_of_not_gt h₀) (markEventWeight_nonneg m hm e₀)
  have hmzero (X : Finset V) (hX : e₀ X) : m X = 0 := by
    have hxp := mass_le_markEventWeight m hm e₀ X hX
    rw [hzero] at hxp
    exact le_antisymm hxp (hm X)
  have hweight (evt : Finset V → Prop) :
      markEventWeight m (fun X => e X ∧ evt X) = markEventWeight m (fun X => e₁ X ∧ evt X) := by
    unfold markEventWeight
    apply Finset.sum_congr rfl
    intro X _
    have hs : e X ↔ e₀ X ∨ e₁ X := pinEvent_split D U i hU hiD X
    by_cases hX : e₀ X
    · simp [hmzero X hX]
    · simp [hs, hX]
  have heq : markObservedConditional m e observe = markObservedConditional m e₁ observe := by
    funext A
    have hden := hweight (fun _ => True)
    unfold markObservedConditional
    rw [hweight]
    congr 1
    simpa only [and_true] using hden
  rw [show markPinRemainderMass m (insert i D) (insert i U) =
    markObservedConditional m e₁ observe from rfl, show markObservedConditional m
      (fun X => X ∩ D = U) (fun X => X \ insert i D) = markObservedConditional m e observe from rfl, heq]
  exact ⟨FiniteCoupling.diagonal _ (markObservedConditional_nonneg m hm e₁ observe) _ marksCover_refl⟩

end OnePin

end ArborealGas
