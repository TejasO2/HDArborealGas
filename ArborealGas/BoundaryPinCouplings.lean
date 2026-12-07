import ArborealGas.StochasticCovering

/-! # Projecting stochastic covering onto the fixed interior labels -/

namespace ArborealGas

open scoped BigOperators

noncomputable def finitePushMass {A X : Type*} [Fintype A] [DecidableEq X]
    (f : A → X) (m : A → ℝ) (x : X) : ℝ :=
  ∑ a, if f a = x then m a else 0

namespace FiniteCoupling

open Classical in
private theorem sum_two_fibers {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    {X : Type*} [DecidableEq X] [DecidableEq Y] (f : A → X) (g : B → Y) (π : A → B → ℝ) (x : X) :
    (∑ y, (∑ a, ∑ b, if f a = x ∧ g b = y then π a b else 0 : ℝ)) =
      finitePushMass f (fun a => ∑ b, π a b) x := by
  classical
  rw [Finset.sum_comm]
  unfold finitePushMass
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  by_cases h : f a = x <;> simp [h, eq_comm]

/-- Push a finite coupling forward through arbitrary maps on each side. -/
noncomputable def push {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    {m : A → ℝ} {n : B → ℝ} {r : A → B → Prop}
    (π : FiniteCoupling m n r) (f : A → X) (g : B → Y) :
    FiniteCoupling (finitePushMass f m) (finitePushMass g n)
      (fun x y => ∃ a b, f a = x ∧ g b = y ∧ r a b) := by
  classical
  refine ⟨fun x y => ∑ a, ∑ b, if f a = x ∧ g b = y then π.mass a b else 0, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    split
    · exact π.mass_nonneg a b
    · rfl
  · intro x
    rw [sum_two_fibers f g π.mass, show (fun a => ∑ b, π.mass a b) = m from funext π.left_marginal]
  · intro y
    have hcomm (x : X) :
        (∑ a, ∑ b, if f a = x ∧ g b = y then π.mass a b else 0) =
          ∑ b, ∑ a, if g b = y ∧ f a = x then π.mass a b else 0 := by
      rw [Finset.sum_comm]
      simp only [and_comm]
    simp only [hcomm]
    rw [sum_two_fibers g f (fun b a => π.mass a b),
      show (fun b => ∑ a, π.mass a b) = n from funext π.right_marginal]
  · intro x y h
    by_contra hn
    have hz (a : A) (b : B) : (if f a = x ∧ g b = y then π.mass a b else 0) = 0 := by
      split_ifs with he
      · exact le_antisymm (le_of_not_gt (fun hp => hn ⟨a,b,he.1,he.2,π.supported a b hp⟩))
          (π.mass_nonneg a b)
      · rfl
    simp only [hz, Finset.sum_const_zero, lt_self_iff_false] at h

end FiniteCoupling

section InteriorPins

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Observing a deterministic function of a conditional observation is the
same as observing their composition directly. -/
theorem finitePushMass_markObservedConditional (m : Finset V → ℝ)
    (event : Finset V → Prop) (f g : Finset V → Finset V) :
    finitePushMass g (markObservedConditional m event f) =
      markObservedConditional m event (g ∘ f) := by
  classical
  funext A
  unfold finitePushMass markObservedConditional
  have hdiv (N : Finset V → ℝ) (D : ℝ) : (∑ B, if g B = A then N B / D else 0) =
      (∑ B, if g B = A then N B else 0) / D := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro B _
    by_cases h : g B = A <;> simp [h]
  rw [hdiv (fun B => markEventWeight m (fun X => event X ∧ f X = B)) (markEventWeight m event)]
  congr 1
  unfold markEventWeight
  have heq (B X : Finset V) :
      (if g B = A then (if event X ∧ f X = B then m X else 0) else 0) =
        if f X = B then (if event X ∧ g (f X) = A then m X else 0) else 0 := by
    by_cases h : f X = B
    · subst B
      by_cases h₁ : event X <;> by_cases h₂ : g (f X) = A <;> simp [h₁,h₂]
    · simp [h]
  calc
    _ = ∑ B, ∑ X, if g B = A then (if event X ∧ f X = B then m X else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases h : g B = A
      · simp only [h, if_pos rfl]
        apply Finset.sum_congr rfl
        intro X _
        by_cases he : event X ∧ f X = B <;> simp [he]
      · simp [h]
    _ = ∑ X, ∑ B, if f X = B then (if event X ∧ g (f X) = A then m X else 0) else 0 := by
      rw [Finset.sum_comm]
      simp only [heq]
    _ = _ := by simp [Function.comp_apply, eq_comm]

omit [Fintype V] in
private theorem inter_sdiff_of_disjoint (A D I : Finset V) (h : Disjoint D I) :
    (A \ D) ∩ I = A ∩ I := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · exact fun ⟨⟨ha, _⟩, hi⟩ => ⟨ha,hi⟩
  · exact fun ⟨ha,hi⟩ => ⟨⟨ha, fun hd => Finset.disjoint_left.mp h hd hi⟩, hi⟩

omit [Fintype V] in
private theorem card_diff_inter_le_of_cover (A B I : Finset V) (h : MarksCover A B) :
    (differingMarks (A ∩ I) (B ∩ I)).card ≤ 1 := by
  refine (Finset.card_le_card (show differingMarks (A ∩ I) (B ∩ I) ⊆ A \ B from ?_)).trans h.2
  intro a ha
  simp only [differingMarks, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at ha ⊢
  rcases ha with ⟨⟨ha,hi⟩, hn⟩ | ⟨⟨hb,hi⟩,hn⟩
  · exact ⟨ha, fun hb => hn ⟨hb,hi⟩⟩
  · exact (hn ⟨h.1 hb,hi⟩).elim

/-- A one-pin coupling on the complement of the pins restricts to a coupling
on any fixed disjoint interior set. -/
theorem restrict_pin_coupling (m : Finset V → ℝ) (D P I : Finset V)
    (event : Finset V → Prop) (hI : Disjoint D I)
    (π : FiniteCoupling
      (markObservedConditional m event (fun A => A \ D))
      (markPinRemainderMass m D P) MarksCover) :
    Nonempty (FiniteCoupling
      (markObservedConditional m event (fun A => A ∩ I))
      (markObservedConditional m (fun A => A ∩ D = P) (fun A => A ∩ I))
      (fun A B => (differingMarks A B).card ≤ 1)) := by
  let project := fun A : Finset V => A ∩ I
  have hobs : project ∘ (fun A => A \ D) = project :=
    funext fun A => inter_sdiff_of_disjoint A D I hI
  have hpush (ev : Finset V → Prop) :
      finitePushMass project (markObservedConditional m ev (fun A => A \ D)) =
        markObservedConditional m ev project := by
    rw [finitePushMass_markObservedConditional, hobs]
  let ρ := (π.push project project).weaken (t := fun A B => (differingMarks A B).card ≤ 1) (by
    rintro A B ⟨a,b,rfl,rfl,hab⟩
    exact card_diff_inter_le_of_cover a b I hab)
  change Nonempty (FiniteCoupling (markObservedConditional m event project)
    (markObservedConditional m (fun A => A ∩ D = P) project) _)
  rw [← hpush event, ← hpush (fun A => A ∩ D = P)]
  exact ⟨ρ⟩

end InteriorPins

/-- Force the boundary labels in any order. The interior discrepancy cost is
at most the number of forced labels. -/
theorem forceMarkPins_interior (cover : StrongRayleighStochasticCovering) {V : Type}
    [Fintype V] [DecidableEq V] (m : Finset V → ℝ)
    (hm : ∀ X, 0 ≤ m X) (htotal : ∑ X, m X = 1) (hstable : StronglyRayleigh m)
    (D I : Finset V) (hI : Disjoint D I)
    (hpositive : ∀ P ⊆ D, 0 < markPinWeight m P P) :
    Nonempty (FiniteCoupling
      (markObservedConditional m (fun _ => True) (fun A => A ∩ I))
      (markObservedConditional m (fun A => A ∩ D = D) (fun A => A ∩ I))
      (fun A B => (differingMarks A B).card ≤ D.card)) := by
  induction D using Finset.induction_on with
  | empty =>
    have hE : (fun A : Finset V => A ∩ ∅ = (∅ : Finset V)) = fun _ => True := by
      funext A
      simp
    rw [hE]
    exact ⟨FiniteCoupling.diagonal _ (fun _ => markObservedConditional_nonneg m hm _ _ _)
      _ (by intro A; simp)⟩
  | @insert i D hi ih =>
    obtain ⟨π⟩ := ih (Finset.disjoint_left.mpr fun _ hD hIn =>
        Finset.disjoint_left.mp hI (Finset.mem_insert_of_mem hD) hIn)
      (fun P hP => hpositive P (hP.trans (Finset.subset_insert i D)))
    obtain ⟨q⟩ := forcePositiveMarkPin cover m hm htotal hstable D D i (fun _ h => h) hi
      (hpositive (insert i D) (fun _ h => h))
    obtain ⟨ρ⟩ := restrict_pin_coupling m (insert i D) (insert i D) I
      (fun A => A ∩ D = D) hI q
    refine ⟨(π.glue ρ).weaken ?_⟩
    rintro A C ⟨B,hAB,hBC⟩
    rw [Finset.card_insert_of_not_mem hi]
    exact (card_differingMarks_triangle A B C).trans (Nat.add_le_add hAB hBC)

end ArborealGas
