import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Field factors under merging classes

Each class contributes one empty choice and one choice for each possible
mark in that class. Merging classes removes choices because the merged
class can hold at most one mark.
-/

namespace ArborealGas

open Finset

/-- Mark partition function of a partition of a finite support. -/
noncomputable def classFieldWeight {A X : Type*} [DecidableEq X] (V : Finset A)
    (cls : A → X) (h : ℝ) : ℝ :=
  ∏ x ∈ V.image cls, (1 + h * ((V.filter (fun a => cls a = x)).card : ℝ))

/-- The factor for the combined mass is at most the product of the
factors for the individual masses. -/
theorem one_add_mul_sum_le_prod {X : Type*} (W : Finset X) (mass : X → ℝ)
    (hmass : ∀ x, 0 ≤ mass x) {h : ℝ} (hh : 0 ≤ h) :
    1 + h * (∑ x ∈ W, mass x) ≤ ∏ x ∈ W, (1 + h * mass x) := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | @insert a W ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, mul_add]
    have ha0 := mul_nonneg hh (hmass a)
    have hs0 := mul_nonneg hh (Finset.sum_nonneg (fun x _ => hmass x) :
      0 ≤ ∑ x ∈ W, mass x)
    calc
      _ ≤ (1 + h * mass a) * (1 + h * ∑ x ∈ W, mass x) := by
        nlinarith only [mul_nonneg ha0 hs0]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one ha0)

/-- Composing the class labels with a merging map can only decrease the
field factor. -/
theorem classFieldWeight_merge_le {A X Y : Type*} [DecidableEq X] [DecidableEq Y] (V : Finset A)
    (old : A → X) (merge : X → Y) {h : ℝ} (hh : 0 ≤ h) :
    classFieldWeight V (merge ∘ old) h ≤ classFieldWeight V old h := by
  classical
  unfold classFieldWeight
  let YV := V.image (merge ∘ old)
  let XV := V.image old
  have hmap : ∀ x ∈ XV, merge x ∈ YV := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem (merge ∘ old) ha
  rw [← Finset.prod_fiberwise_of_maps_to hmap
    (fun x => 1 + h * ((V.filter (fun a => old a = x)).card : ℝ))]
  refine Finset.prod_le_prod (fun y _ => by positivity) (fun y _ => ?_)
  let W := V.filter (fun a => (merge ∘ old) a = y)
  have hW : W.image old = XV.filter (fun x => merge x = y) := by
    ext x
    simp only [W, XV, Finset.mem_image, Finset.mem_filter, Function.comp_apply]
    constructor
    · rintro ⟨a, ⟨ha, hma⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hma⟩
    · rintro ⟨⟨a, ha, rfl⟩, hma⟩
      exact ⟨a, ⟨ha, hma⟩, rfl⟩
  have hcard : W.card = ∑ x ∈ XV.filter (fun x => merge x = y),
      (V.filter (fun a => old a = x)).card := by
    rw [Finset.card_eq_sum_card_image old W, hW]
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1
    ext a
    simp only [W, Finset.mem_filter, Function.comp_apply]
    have hx' := (Finset.mem_filter.mp hx).2
    constructor
    · exact fun ⟨⟨ha, _⟩, heq⟩ => ⟨ha, heq⟩
    · rintro ⟨ha, heq⟩
      exact ⟨⟨ha, heq ▸ hx'⟩, heq⟩
  change 1 + h * (W.card : ℝ) ≤ _
  rw [hcard, Nat.cast_sum]
  exact one_add_mul_sum_le_prod _ _ (fun _ => Nat.cast_nonneg _) hh

/-- Changing class labels pointwise on the support leaves the mark
partition function unchanged. -/
theorem classFieldWeight_congr {A X : Type*} [DecidableEq X] (V : Finset A) {f g : A → X} {h : ℝ}
    (he : ∀ a ∈ V, f a = g a) : classFieldWeight V f h = classFieldWeight V g h := by
  classical
  unfold classFieldWeight
  have himage : V.image f = V.image g := Finset.image_congr (fun a ha => he a ha)
  refine Finset.prod_congr himage (fun x _ => ?_)
  have hfilter : V.filter (fun a => f a = x) = V.filter (fun a => g a = x) := by
    ext a
    simp only [Finset.mem_filter]
    exact and_congr_right fun ha => by rw [he a ha]
  rw [hfilter]

end ArborealGas
