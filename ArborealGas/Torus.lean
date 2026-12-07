import ArborealGas.Forest

/-!
# The marked finite-volume torus law

At nonnegative field, a forest on the torus with an extra ghost vertex
has the product weight of its bulk and ghost edges. Connectivity between
bulk vertices is computed after removing the ghost.
-/

namespace ArborealGas

open scoped BigOperators

/-- The geometric torus sequence has side lengths L, L², L³, … .
A side of at least three avoids loops and identifies no pair of directed
steps with each other. -/
structure TorusScale where
  L : ℕ
  three_le : 3 ≤ L

def TorusScale.side (scale : TorusScale) (n : ℕ) : ℕ :=
  scale.L ^ (n + 1)

instance (scale : TorusScale) (n : ℕ) : NeZero (scale.side n) :=
  ⟨pow_ne_zero _ (by have := scale.three_le; omega)⟩

abbrev TorusSite (scale : TorusScale) (d n : ℕ) := Fin d → ZMod (scale.side n)

/-- The quotient map from the lattice into the torus. -/
def torusSite (scale : TorusScale) {d : ℕ} (n : ℕ) (x : Lattice d) :
    TorusSite scale d n := fun i => (x i : ZMod (scale.side n))

/-- Each bulk edge changes exactly one coordinate by one cyclic step. -/
def torusGraph (scale : TorusScale) (d n : ℕ) : SimpleGraph (TorusSite scale d n) where
  Adj a b := a ≠ b ∧ ∃ i : Fin d, (a i - b i = 1 ∨ b i - a i = 1) ∧ ∀ j, j ≠ i → a j = b j
  symm := by
    rintro a b ⟨hne, i, hi, he⟩
    exact ⟨hne.symm, i, hi.symm, fun j hj => (he j hj).symm⟩
  loopless := fun _ h => h.1 rfl

/-- None represents the ghost, and some x represents the bulk vertex x. -/
def markedTorusGraph (scale : TorusScale) (d n : ℕ) : SimpleGraph (Option (TorusSite scale d n)) where
  Adj
    | some a, some b => (torusGraph scale d n).Adj a b
    | none, none => False
    | some _, none => True
    | none, some _ => True
  symm := by
    intro a b
    cases a <;> cases b <;> simp_all
    intro h
    exact (torusGraph scale d n).symm h
  loopless := by
    intro a
    cases a
    · exact id
    · exact (torusGraph scale d n).loopless _

/-- Erase the ghost and its incident edges. -/
def torusBulk {V : Type*} (G : SimpleGraph (Option V)) : SimpleGraph V :=
  G.comap some

/-- A tree is unmarked if its bulk component contains no occupied ghost edge. -/
def torusUnmarked {V : Type*} (G : SimpleGraph (Option V)) (a : V) : Prop :=
  ∀ b : V, (torusBulk G).Reachable a b → ¬ G.Adj (some b) none

private theorem walk_to_ghost_has_mark {V : Type*} {G : SimpleGraph (Option V)}
    {u v : Option V} (p : G.Walk u v) :
    ∀ a, u = some a → v = none →
      ∃ b, (torusBulk G).Reachable a b ∧ G.Adj (some b) none := by
  induction p with
  | nil => intro a ha hv; rw [hv] at ha; cases ha
  | @cons u w v there rest ih =>
    intro a ha hv
    subst u
    cases w with
    | none => exact ⟨a, SimpleGraph.Reachable.rfl, there⟩
    | some b =>
      obtain ⟨c, hbc, hc⟩ := ih b rfl hv
      have hab : (torusBulk G).Adj a b := there
      exact ⟨c, hab.reachable.trans hbc, hc⟩

/-- The unmarked-tree event means no connection to the ghost in the
enlarged graph, exactly as in the BCH one- and two-point observables. -/
theorem torusUnmarked_iff_not_ghost_reachable {V : Type*}
    (G : SimpleGraph (Option V)) (a : V) :
    torusUnmarked G a ↔ ¬ G.Reachable (some a) none := by
  constructor
  · rintro hU ⟨p⟩
    obtain ⟨b, hab, hb⟩ := walk_to_ghost_has_mark p a rfl rfl
    exact hU b hab hb
  · intro hU b hab hb
    exact hU ((hab.map (SimpleGraph.Hom.comap some G)).trans hb.reachable)

/-- An acyclic ghost-enlarged graph has at most one ghost edge per bulk
component. -/
theorem torusGhostMark_unique {V : Type*} {G : SimpleGraph (Option V)}
    (hG : G.IsAcyclic) {a b : V} (hab : (torusBulk G).Reachable a b)
    (ha : G.Adj (some a) none) (hb : G.Adj (some b) none) :
    a = b := by
  classical
  by_contra hne
  obtain ⟨q⟩ := hab
  let emb : torusBulk G ↪g G := SimpleGraph.Embedding.comap
    ⟨some, Option.some_injective V⟩ G
  let p : G.Walk (some a) (some b) := (q.toPath : (torusBulk G).Walk a b).map emb.toHom
  have hp : p.IsPath := SimpleGraph.Walk.map_isPath_of_injective emb.injective q.toPath.2
  let t : G.Walk (some a) (some b) := .cons ha (.cons hb.symm .nil)
  have ht : t.IsPath := by
    dsimp [t]
    simp [SimpleGraph.Walk.cons_isPath_iff, hne]
  have heq : p = t := congrArg Subtype.val (hG.path_unique (⟨p, hp⟩) (⟨t, ht⟩))
  have hnot : none ∉ p.support := by
    unfold p
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨v, _, hv⟩
    change some v = none at hv
    cases hv
  apply hnot
  rw [heq]
  simp [t]

/-- Bulk edges contribute β and occupied ghost edges contribute h. Graphs
outside the finite forest sample space have zero weight. The positive part
extends probabilities to negative values of β or h for total notation. -/
noncomputable def torusForestWeight (scale : TorusScale) (d n : ℕ) (β h : ℝ)
    (G : SimpleGraph (Option (TorusSite scale d n))) : ℝ := by
  classical
  exact if G ≤ markedTorusGraph scale d n ∧ G.IsAcyclic then
    (max 0 β) ^ (torusBulk G).edgeSet.ncard *
      (max 0 h) ^ (Finset.univ.filter fun a => G.Adj (some a) none).card
    else 0

theorem torusForestWeight_nonneg (scale : TorusScale) (d n : ℕ) (β h : ℝ)
    (G : SimpleGraph (Option (TorusSite scale d n))) :
    0 ≤ torusForestWeight scale d n β h G := by
  classical
  unfold torusForestWeight
  split_ifs
  · exact mul_nonneg (pow_nonneg (le_max_left _ _) _) (pow_nonneg (le_max_left _ _) _)
  · exact le_rfl

@[simp]
theorem torusForestWeight_bot (scale : TorusScale) (d n : ℕ) (β h : ℝ) :
    torusForestWeight scale d n β h ⊥ = 1 := by
  classical
  have hbulk : torusBulk (⊥ : SimpleGraph (Option (TorusSite scale d n))) = ⊥ := rfl
  simp [torusForestWeight, hbulk, SimpleGraph.edgeSet_bot]

noncomputable def torusPartition (scale : TorusScale) (d n : ℕ) (β h : ℝ) : ℝ :=
  ∑ G, torusForestWeight scale d n β h G

theorem torusPartition_pos (scale : TorusScale) (d n : ℕ) (β h : ℝ) :
    0 < torusPartition scale d n β h := by
  classical
  unfold torusPartition
  have he := Finset.single_le_sum (fun G _ => torusForestWeight_nonneg scale d n β h G)
    (Finset.mem_univ (α := SimpleGraph (Option (TorusSite scale d n))) ⊥)
  simp only [torusForestWeight_bot] at he
  linarith

noncomputable def torusProbability (scale : TorusScale) (d n : ℕ) (β h : ℝ)
    (event : SimpleGraph (Option (TorusSite scale d n)) → Prop) : ℝ := by
  classical
  exact (∑ G ∈ Finset.univ.filter event, torusForestWeight scale d n β h G) /
    torusPartition scale d n β h

theorem torusProbability_range (scale : TorusScale) (d n : ℕ) (β h : ℝ)
    (event : SimpleGraph (Option (TorusSite scale d n)) → Prop) :
    0 ≤ torusProbability scale d n β h event ∧ torusProbability scale d n β h event ≤ 1 := by
  classical
  unfold torusProbability
  have hden := torusPartition_pos scale d n β h
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun G _ => torusForestWeight_nonneg scale d n β h G) hden.le
  · apply (div_le_iff₀ hden).mpr
    simpa [torusPartition] using
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun G _ _ => torusForestWeight_nonneg scale d n β h G)

/-- The probability that each specified lattice site projects to a distinct
unmarked torus tree. Colliding projected sites fail the distinctness test. -/
noncomputable def periodicPattern (scale : TorusScale) (d : ℕ) (β h : ℝ) (n : ℕ)
    (S : Finset (Lattice d)) : ℝ :=
  torusProbability scale d n β h (fun G =>
    (∀ a ∈ S, torusUnmarked G (torusSite scale n a)) ∧
    ∀ a ∈ S, ∀ b ∈ S, (torusBulk G).Reachable (torusSite scale n a) (torusSite scale n b) → a = b)

/-- The BCH two-point observable: a bulk connection and no ghost mark
in the resulting component. -/
noncomputable def periodicTwoPoint (scale : TorusScale) (d : ℕ) (β h : ℝ) (n : ℕ)
    (x : Lattice d) : ℝ :=
  torusProbability scale d n β h (fun G =>
    (torusBulk G).Reachable (torusSite scale n (0 : Lattice d)) (torusSite scale n x) ∧
      torusUnmarked G (torusSite scale n (0 : Lattice d)))

theorem periodicPattern_range (scale : TorusScale) (d : ℕ) (β h : ℝ) (n : ℕ)
    (S : Finset (Lattice d)) :
    0 ≤ periodicPattern scale d β h n S ∧ periodicPattern scale d β h n S ≤ 1 :=
  torusProbability_range scale d n β h _

/-- The finite-volume one-point observable is the diagonal two-point value. -/
theorem periodicTwoPoint_zero (scale : TorusScale) (d : ℕ) (β h : ℝ) (n : ℕ) :
    periodicTwoPoint scale d β h n 0 = periodicPattern scale d β h n {0} := by
  simp only [periodicTwoPoint, periodicPattern]
  congr 1
  funext G
  simp [SimpleGraph.Reachable.rfl]

private def graphPullback {V : Type*} (e : V ≃ V) : SimpleGraph V ≃ SimpleGraph V where
  toFun := fun G => G.comap e
  invFun := fun G => G.comap e.symm
  left_inv G := by ext a b; simp [SimpleGraph.comap]
  right_inv G := by ext a b; simp [SimpleGraph.comap]

private theorem isAcyclic_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsAcyclic ↔ H.IsAcyclic := by
  constructor
  · intro hy v p hp
    exact hy (p.map e.symm.toHom) (hp.map e.symm.injective)
  · intro hy v p hp
    exact hy (p.map e.toHom) (hp.map e.injective)

private theorem torusWeight_pullback (scale : TorusScale) (d n : ℕ) (β h : ℝ)
    (e : TorusSite scale d n ≃ TorusSite scale d n)
    (he : ∀ a b, (torusGraph scale d n).Adj (e a) (e b) ↔ (torusGraph scale d n).Adj a b)
    (G : SimpleGraph (Option (TorusSite scale d n))) :
    torusForestWeight scale d n β h (graphPullback e.optionCongr G) =
      torusForestWeight scale d n β h G := by
  classical
  let H := graphPullback e.optionCongr G
  let host := markedTorusGraph scale d n
  have hHost : ∀ a b, host.Adj (e.optionCongr a) (e.optionCongr b) ↔ host.Adj a b := by
    intro a b
    cases a <;> cases b <;> simp [host, markedTorusGraph, he]
  have html : H ≤ host ↔ G ≤ host := by
    constructor
    · intro h₁ a b hab
      have hx : H.Adj (e.optionCongr.symm a) (e.optionCongr.symm b) := by
        simpa [H, graphPullback] using hab
      simpa using (hHost (e.optionCongr.symm a) (e.optionCongr.symm b)).mpr (h₁ hx)
    · intro h₁ a b hab
      exact (hHost a b).mp (h₁ hab)
  have hc : H.IsAcyclic ↔ G.IsAcyclic := isAcyclic_iso (SimpleGraph.Iso.comap e.optionCongr G)
  have hBulk : (torusBulk H).edgeSet.ncard = (torusBulk G).edgeSet.ncard :=
    Set.Nat.card_coe_set_eq _ ▸ Set.Nat.card_coe_set_eq _ ▸
      Nat.card_congr (SimpleGraph.Iso.comap e (torusBulk G)).mapEdgeSet
  have hGhost : (Finset.univ.filter fun a => H.Adj (some a) none).card =
      (Finset.univ.filter fun a => G.Adj (some a) none).card := by
    apply Finset.card_equiv e
    intro a
    simp [H, graphPullback]
  change torusForestWeight scale d n β h H = torusForestWeight scale d n β h G
  simp only [torusForestWeight, show markedTorusGraph scale d n = host from rfl, html, hc, hBulk, hGhost]

/-- The observable at one site is translation invariant at every volume. -/
theorem periodicPattern_singleton (scale : TorusScale) (d : ℕ) (β h : ℝ) (n : ℕ)
    (a : Lattice d) :
    periodicPattern scale d β h n {a} = periodicPattern scale d β h n {0} := by
  classical
  let e : TorusSite scale d n ≃ TorusSite scale d n := Equiv.addRight (torusSite scale n a)
  let f := graphPullback e.optionCongr
  have he (v w : TorusSite scale d n) :
      (torusGraph scale d n).Adj (e v) (e w) ↔ (torusGraph scale d n).Adj v w := by
    simp [torusGraph, e, e.injective.eq_iff, Pi.add_apply]
  have h0 : e (torusSite scale n (0 : Lattice d)) = torusSite scale n a := by
    ext i
    simp [e, torusSite]
  have hEvent (G : SimpleGraph (Option (TorusSite scale d n))) :
      torusUnmarked (f G) (torusSite scale n (0 : Lattice d)) ↔ torusUnmarked G (torusSite scale n a) := by
    let iso : torusBulk (f G) ≃g torusBulk G := SimpleGraph.Iso.comap e (torusBulk G)
    have hIso (v : TorusSite scale d n) : iso v = e v := rfl
    constructor
    · intro hU b hb hg
      have hreach : (torusBulk (f G)).Reachable (torusSite scale n 0) (e.symm b) :=
        (SimpleGraph.Iso.reachable_iff (φ := iso)).mp
          (by simpa only [hIso, h0, Equiv.apply_symm_apply] using hb)
      exact hU (e.symm b) hreach (by simpa [f, graphPullback] using hg)
    · intro hU b hb hg
      have hreach := (SimpleGraph.Iso.reachable_iff (φ := iso)).mpr hb
      exact hU (e b) (by simpa only [hIso, h0] using hreach) hg
  unfold periodicPattern torusProbability
  congr 1
  apply Finset.sum_equiv f
  · intro G
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      forall_eq, imp_true_iff, and_true] using (hEvent G).symm
  · intro G _
    exact (torusWeight_pullback scale d n β h e he G).symm

/-- Translating all tested sites leaves the finite torus pattern probability unchanged. -/
theorem periodicPattern_translate (scale : TorusScale) (d : ℕ) (β h : ℝ) (n : ℕ)
    (a : Lattice d) (S : Finset (Lattice d)) :
    periodicPattern scale d β h n (S.image (fun x => a + x)) = periodicPattern scale d β h n S := by
  classical
  let e : TorusSite scale d n ≃ TorusSite scale d n := Equiv.addRight (torusSite scale n a)
  let f := graphPullback e.optionCongr
  have he (v w : TorusSite scale d n) :
      (torusGraph scale d n).Adj (e v) (e w) ↔ (torusGraph scale d n).Adj v w := by
    simp [torusGraph, e, e.injective.eq_iff, Pi.add_apply]
  have hSite (x : Lattice d) : e (torusSite scale n x) = torusSite scale n (a + x) := by
    ext i
    simp [e, torusSite, add_comm]
  unfold periodicPattern torusProbability
  congr 1
  apply Finset.sum_equiv f
  · intro G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    have hU (u : Lattice d) :
        torusUnmarked G (torusSite scale n (a + u)) ↔
          torusUnmarked (f G) (torusSite scale n u) := by
      rw [torusUnmarked_iff_not_ghost_reachable, torusUnmarked_iff_not_ghost_reachable]
      let iso : f G ≃g G := SimpleGraph.Iso.comap e.optionCongr G
      apply not_congr
      have hi := SimpleGraph.Iso.reachable_iff (φ := iso)
        (u := some (torusSite scale n u)) (v := none)
      change G.Reachable (some (e (torusSite scale n u))) none ↔
        (f G).Reachable (some (torusSite scale n u)) none at hi
      rwa [hSite] at hi
    have hR (u v : Lattice d) :
        (torusBulk G).Reachable (torusSite scale n (a + u)) (torusSite scale n (a + v)) ↔
        (torusBulk (f G)).Reachable (torusSite scale n u) (torusSite scale n v) := by
      let iso : torusBulk (f G) ≃g torusBulk G := SimpleGraph.Iso.comap e (torusBulk G)
      have hi := SimpleGraph.Iso.reachable_iff (φ := iso)
        (u := torusSite scale n u) (v := torusSite scale n v)
      change (torusBulk G).Reachable (e (torusSite scale n u)) (e (torusSite scale n v)) ↔
        (torusBulk (f G)).Reachable (torusSite scale n u) (torusSite scale n v) at hi
      rwa [hSite, hSite] at hi
    simp only [hU,hR,add_right_inj]
  · intro G _
    exact (torusWeight_pullback scale d n β h e he G).symm

/-- A finite-volume bulk two-point probability depends only on the displacement. -/
theorem torusTwoPoint_translate (scale : TorusScale) (d : ℕ) (β h : ℝ) (n : ℕ)
    (a b : Lattice d) :
    torusProbability scale d n β h (fun G =>
      (torusBulk G).Reachable (torusSite scale n a) (torusSite scale n b) ∧
      torusUnmarked G (torusSite scale n a)) = periodicTwoPoint scale d β h n (b - a) := by
  classical
  let e : TorusSite scale d n ≃ TorusSite scale d n := Equiv.addRight (torusSite scale n a)
  let f := graphPullback e.optionCongr
  have he (v w : TorusSite scale d n) :
      (torusGraph scale d n).Adj (e v) (e w) ↔ (torusGraph scale d n).Adj v w := by
    simp [torusGraph, e, e.injective.eq_iff, Pi.add_apply]
  have h0 : e (torusSite scale n (0 : Lattice d)) = torusSite scale n a := by
    ext i
    simp [e, torusSite]
  have hb : e (torusSite scale n (b - a)) = torusSite scale n b := by
    ext i
    simp [e, torusSite, Int.cast_sub]
  have hUnmarked (G : SimpleGraph (Option (TorusSite scale d n))) :
      torusUnmarked G (torusSite scale n a) ↔
      torusUnmarked (f G) (torusSite scale n (0 : Lattice d)) := by
    rw [torusUnmarked_iff_not_ghost_reachable, torusUnmarked_iff_not_ghost_reachable]
    let iso : f G ≃g G := SimpleGraph.Iso.comap e.optionCongr G
    have hi := SimpleGraph.Iso.reachable_iff (φ := iso)
      (u := some (torusSite scale n (0 : Lattice d))) (v := none)
    change G.Reachable (some (e (torusSite scale n 0))) none ↔
      (f G).Reachable (some (torusSite scale n 0)) none at hi
    rw [h0] at hi
    exact not_congr hi
  unfold periodicTwoPoint torusProbability
  congr 1
  apply Finset.sum_equiv f
  · intro G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr ?_ (hUnmarked G)
    let iso : torusBulk (f G) ≃g torusBulk G := SimpleGraph.Iso.comap e (torusBulk G)
    have hi := SimpleGraph.Iso.reachable_iff (φ := iso)
      (u := torusSite scale n 0) (v := torusSite scale n (b - a))
    change (torusBulk G).Reachable (e (torusSite scale n 0)) (e (torusSite scale n (b - a))) ↔
      (torusBulk (f G)).Reachable (torusSite scale n 0) (torusSite scale n (b - a)) at hi
    simpa only [h0, hb] using hi
  · intro G _
    exact (torusWeight_pullback scale d n β h e he G).symm

/-- Finite-torus event probabilities are continuous in the field. -/
theorem continuous_torusProbability (scale : TorusScale) (d n : ℕ) (β : ℝ)
    (event : SimpleGraph (Option (TorusSite scale d n)) → Prop) :
    Continuous (fun h => torusProbability scale d n β h event) := by
  classical
  have hweight (G : SimpleGraph (Option (TorusSite scale d n))) :
      Continuous (fun h => torusForestWeight scale d n β h G) := by
    unfold torusForestWeight
    split_ifs
    · exact continuous_const.mul ((continuous_const.max continuous_id).pow _)
    · exact continuous_const
  unfold torusProbability torusPartition
  exact (continuous_finset_sum _ (fun G _ => hweight G)).div
    (continuous_finset_sum _ (fun G _ => hweight G)) (fun h => (torusPartition_pos scale d n β h).ne')

theorem measurable_periodicPattern (scale : TorusScale) (d : ℕ) (β : ℝ) (n : ℕ)
    (S : Finset (Lattice d)) : Measurable (fun h => periodicPattern scale d β h n S) :=
  (continuous_torusProbability scale d n β _).measurable

@[simp]
theorem periodicPattern_empty (scale : TorusScale) (d : ℕ) (β h : ℝ) (n : ℕ) :
    periodicPattern scale d β h n ∅ = 1 := by
  classical
  unfold periodicPattern torusProbability
  simp
  exact div_self (torusPartition_pos scale d n β h).ne'

/-- At field zero in finite volume, every site is unmarked almost surely.
The small-field limit used in the theorem can be smaller because its
volume limit is taken first. -/
theorem periodicPattern_zeroField_singleton (scale : TorusScale) (d : ℕ) (β : ℝ)
    (n : ℕ) (a : Lattice d) : periodicPattern scale d β 0 n {a} = 1 := by
  classical
  rw [periodicPattern_singleton]
  unfold periodicPattern torusProbability
  apply (div_eq_iff (torusPartition_pos scale d n β 0).ne').mpr
  rw [one_mul, Finset.sum_filter]
  unfold torusPartition
  apply Finset.sum_congr rfl
  intro G _
  simp only [Finset.mem_singleton, forall_eq, imp_true_iff, and_true]
  by_cases hU : torusUnmarked G (torusSite scale n (0 : Lattice d))
  · simp [hU]
  · rw [if_neg hU]
    symm
    unfold torusForestWeight
    split_ifs
    · unfold torusUnmarked at hU
      push_neg at hU
      obtain ⟨b, _, hb⟩ := hU
      have hpos : (Finset.univ.filter fun a => G.Adj (some a) none).card ≠ 0 :=
        (Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩).ne'
      simp [zero_pow hpos]
    · rfl

end ArborealGas
