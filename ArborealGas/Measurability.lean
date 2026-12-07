import ArborealGas.Forest

/-!
# Measurability of connectivity events

The edge cylinder σ-algebra detects finite walks, and the lattice is
countable. This gives measurability of the finite- and infinite-tree events.
-/

namespace ArborealGas

open MeasureTheory

theorem measurableSet_edge {d : ℕ} (a b : Lattice d) :
    MeasurableSet {ω : Configuration d | ω.Adj a b} :=
  MeasurableSpace.measurableSet_generateFrom ⟨a, b, rfl⟩

/-- A walk of an exact length, described in terms of its successive edges. -/
private def walksIn {d : ℕ} (ω : Configuration d) : ℕ → Lattice d → Lattice d → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, ω.Adj a c ∧ walksIn ω n c b

private theorem measurableSet_walksIn {d : ℕ} (n : ℕ) (a b : Lattice d) :
    MeasurableSet {ω : Configuration d | walksIn ω n a b} := by
  induction n generalizing a with
  | zero =>
      simp only [walksIn]
      by_cases h : a = b
      · simp [h]
      · simp [h]
  | succ n ih =>
      have hEq : {ω : Configuration d | walksIn ω (n + 1) a b} =
          ⋃ c : Lattice d, {ω | ω.Adj a c} ∩ {ω | walksIn ω n c b} := by
        ext ω
        simp [walksIn]
      rw [hEq]
      exact MeasurableSet.iUnion (fun c => (measurableSet_edge a c).inter (ih c))

private theorem walksIn_of_walk {d : ℕ} {ω : Configuration d} {a b : Lattice d}
    (w : ω.Walk a b) : walksIn ω w.length a b := by
  induction w with
  | nil => rfl
  | @cons a c b hac w ih => exact ⟨c, hac, ih⟩

private theorem reachable_of_walksIn {d : ℕ} {ω : Configuration d}
    {n : ℕ} {a b : Lattice d} (h : walksIn ω n a b) : ω.Reachable a b := by
  induction n generalizing a with
  | zero =>
      change a = b at h
      subst b
      exact SimpleGraph.Reachable.rfl
  | succ n ih =>
      rcases h with ⟨c, hac, hc⟩
      exact hac.reachable.trans (ih hc)

theorem measurableSet_reachable {d : ℕ} (a b : Lattice d) :
    MeasurableSet {ω : Configuration d | ω.Reachable a b} := by
  have hEq : {ω : Configuration d | ω.Reachable a b} =
      ⋃ n : ℕ, {ω | walksIn ω n a b} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨w⟩
      exact ⟨w.length, walksIn_of_walk w⟩
    · rintro ⟨n, hn⟩
      exact reachable_of_walksIn hn
  rw [hEq]
  exact MeasurableSet.iUnion (fun n => measurableSet_walksIn n a b)

theorem measurableSet_tree_mem {d : ℕ} (a b : Lattice d) :
    MeasurableSet {ω : Configuration d | b ∈ tree ω a} := by
  have hEq : {ω : Configuration d | b ∈ tree ω a} = {ω | ω.Reachable b a} := by
    ext ω
    exact SimpleGraph.ConnectedComponent.eq
  rw [hEq]
  exact measurableSet_reachable b a

/-- The set of configurations in which the tree at a fixed site is finite. -/
theorem measurableSet_finiteTreeAt {d : ℕ} (a : Lattice d) :
    MeasurableSet {ω : Configuration d | (tree ω a).Finite} := by
  classical
  have hEq : {ω : Configuration d | (tree ω a).Finite} =
      ⋃ s : Finset (Lattice d), ⋂ b : Lattice d,
        {ω | b ∈ tree ω a → b ∈ s} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨h.toFinset, fun b hb => h.mem_toFinset.mpr hb⟩
    · rintro ⟨s, hs⟩
      exact s.finite_toSet.subset (fun b hb => hs b hb)
  rw [hEq]
  refine MeasurableSet.iUnion (fun s => MeasurableSet.iInter (fun b => ?_))
  by_cases hb : b ∈ s
  · simp [hb]
  · have he : {ω : Configuration d | b ∈ tree ω a → b ∈ s} =
        {ω : Configuration d | b ∈ tree ω a}ᶜ := by
      ext ω
      simp [hb]
    rw [he]
    exact (measurableSet_tree_mem a b).compl

theorem measurableSet_percolatesAt {d : ℕ} (a : Lattice d) :
    MeasurableSet (percolatesAt a) :=
  (measurableSet_finiteTreeAt a).compl

/-- Two vertices have the same tree exactly when they are connected. -/
theorem tree_eq_iff_reachable {d : ℕ} (ω : Configuration d) (a b : Lattice d) :
    tree ω a = tree ω b ↔ ω.Reachable a b :=
  SimpleGraph.ConnectedComponent.supp_inj.trans SimpleGraph.ConnectedComponent.eq

theorem measurableSet_sameInfinite {d : ℕ} (a b : Lattice d) :
    MeasurableSet (sameInfinite a b) := by
  simpa [sameInfinite, percolatesAt, tree_eq_iff_reachable, Set.setOf_and] using
    (measurableSet_reachable a b).inter (measurableSet_percolatesAt a)

theorem measurableSet_sameFinite {d : ℕ} (a b : Lattice d) :
    MeasurableSet (sameFinite a b) := by
  simpa [sameFinite, tree_eq_iff_reachable, Set.setOf_and] using
    (measurableSet_reachable a b).inter (measurableSet_finiteTreeAt a)

theorem measurableSet_separatedFinite {d : ℕ} (S : Finset (Lattice d)) :
    MeasurableSet (separatedFinite S) := by
  classical
  let vertices := (↑S : Set (Lattice d))
  have hEq : separatedFinite S =
      (⋂ a : vertices, {ω | (tree ω a).Finite}) ∩
      ⋂ a : vertices, ⋂ b : vertices, {ω | ¬ ω.Reachable (a : Lattice d) b ∨ a = b} := by
    ext ω
    simp only [separatedFinite, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, vertices,
      Set.InjOn, Subtype.forall, Finset.mem_coe, Subtype.mk.injEq, tree_eq_iff_reachable]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, fun a ha b hb => ?_⟩
      by_cases hab : ω.Reachable a b
      · exact Or.inr (h₂ ha hb hab)
      · exact Or.inl hab
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      intro a ha b hb hab
      exact (h₂ a ha b hb).resolve_left (fun h => h hab)
  rw [hEq]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter (fun a : vertices => measurableSet_finiteTreeAt a.val)
  · apply MeasurableSet.iInter
    intro a
    apply MeasurableSet.iInter
    intro b
    by_cases hab : a = b
    · simp [hab]
    · simpa [hab, Set.compl_setOf] using (measurableSet_reachable a.val b.val).compl

private def witnessesInfiniteTrees {d : ℕ} (ω : Configuration d)
    {k : ℕ} (sites : Fin k → Lattice d) : Prop :=
  (∀ j, ω ∈ percolatesAt (sites j)) ∧
    ∀ i j, tree ω (sites i) = tree ω (sites j) → i = j

private theorem infiniteTrees_iff_witnesses {d : ℕ} (ω : Configuration d) :
    (infiniteTrees ω).Infinite ↔
      ∀ k, ∃ sites : Fin k → Lattice d, witnessesInfiniteTrees ω sites := by
  classical
  constructor
  · intro h k
    letI : Infinite {T // T ∈ infiniteTrees ω} := h.to_subtype
    let trees := Infinite.natEmbedding {T // T ∈ infiniteTrees ω}
    have rep : ∀ j : Fin k, ∃ a : Lattice d,
        (trees j.val).val = tree ω a ∧ (tree ω a).Infinite := by
      intro j
      obtain ⟨a, hEq, hi⟩ := (trees j.val).property
      exact ⟨a, hEq, hEq ▸ hi⟩
    choose sites hsite hinf using rep
    refine ⟨sites, hinf, ?_⟩
    intro i j hij
    apply Fin.ext
    apply trees.injective
    apply Subtype.ext
    exact (hsite i).trans (hij.trans (hsite j).symm)
  · intro h hi
    letI := hi.fintype
    let k := Fintype.card {T // T ∈ infiniteTrees ω} + 1
    obtain ⟨sites, hfin, hinj⟩ := h k
    let f : Fin k → {T // T ∈ infiniteTrees ω} :=
      fun i => ⟨tree ω (sites i), ⟨sites i, rfl, hfin i⟩⟩
    have hf : Function.Injective f := fun i j hij => hinj i j (congrArg Subtype.val hij)
    have hcard := Fintype.card_le_of_injective f hf
    simp [k] at hcard

/-- Infinitely many infinite trees can be witnessed by arbitrarily large
finite lists of distinct infinite components. -/
theorem measurableSet_infiniteTreeEvent (d : ℕ) : MeasurableSet (infiniteTreeEvent d) := by
  classical
  have hEq : infiniteTreeEvent d =
      ⋂ k : ℕ, ⋃ sites : Fin k → Lattice d,
        (⋂ j, percolatesAt (sites j)) ∩
          ⋂ i, ⋂ j, {ω | tree ω (sites i) = tree ω (sites j) → i = j} := by
    ext ω
    simpa only [infiniteTreeEvent, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      witnessesInfiniteTrees] using infiniteTrees_iff_witnesses ω
  rw [hEq]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro sites
  apply MeasurableSet.inter (MeasurableSet.iInter (fun j => measurableSet_percolatesAt (sites j)))
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have hSet : {ω : Configuration d | tree ω (sites i) = tree ω (sites j) → i = j} =
        {ω : Configuration d | ω.Reachable (sites i) (sites j)}ᶜ := by
      ext ω
      simp [hij, tree_eq_iff_reachable]
    rw [hSet]
    exact (measurableSet_reachable (sites i) (sites j)).compl

end ArborealGas
