import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Inserting edges between components of a forest

The lemmas here use occupied connectivity. They apply to the graph with
the ghost still present, so the acyclicity check includes ghost edges.
-/

namespace ArborealGas

open SimpleGraph
open scoped Sym2

theorem reachable_preserves {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    (hstep : ∀ ⦃u v⦄, G.Adj u v → P u → P v) {a b : V}
    (hab : G.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons h _ ih => exact ih (hstep h ha)

theorem acyclic_sup_edge_of_not_reachable {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {a b : V} (hab : ¬ G.Reachable a b) :
    (G ⊔ edge a b).IsAcyclic := by
  have hne : a ≠ b := fun h => hab (h ▸ Reachable.rfl)
  have hnot : s(a, b) ∉ G.edgeSet := fun h => hab ((SimpleGraph.mem_edgeSet G).mp h).reachable
  have hedge : (edge a b).edgeSet = {s(a, b)} := by
    rw [edge, edgeSet_fromEdgeSet]
    simp [Sym2.mk_isDiag_iff, hne]
  have hdelete : (G ⊔ edge a b) \ fromEdgeSet {s(a, b)} = G := by
    apply edgeSet_inj.mp
    rw [edgeSet_sdiff, edgeSet_sup, hedge, ← edge, hedge]
    ext e
    simp only [Set.mem_diff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he | he, hneq⟩
      · exact he
      · exact (hneq he).elim
    · intro he
      exact ⟨Or.inl he, fun e_eq => hnot (e_eq ▸ he)⟩
  have hbridge : (G ⊔ edge a b).IsBridge s(a, b) := by
    rw [isBridge_iff, hdelete]
    exact ⟨Or.inr ((edge_adj a b a b).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩), hab⟩
  intro v p hp
  have hexclude : s(a, b) ∉ p.edges :=
    (isBridge_iff_mem_and_forall_cycle_not_mem.mp hbridge).2 _ hp
  have htransfer : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    have he' := p.edges_subset_edgeSet he
    rw [edgeSet_sup, hedge] at he'
    refine he'.resolve_right ?_
    intro h
    have hEq := Set.mem_singleton_iff.mp h
    exact hexclude (hEq ▸ he)
  exact hG (p.transfer G htransfer) (hp.transfer htransfer)

/-- The ambient graph can connect along the inserted path. -/
theorem reachable_after_inserting_path {V : Type*} {G H : SimpleGraph V} {a b : V}
    (p : H.Walk a b) : (G ⊔ fromEdgeSet p.edgeSet).Reachable a b := by
  refine ⟨p.transfer _ ?_⟩
  intro e he
  rw [edgeSet_sup, edgeSet_fromEdgeSet]
  exact Or.inr ⟨he, fun h => not_isDiag_of_mem_edgeSet H (p.edges_subset_edgeSet he) h⟩

/-- Adding a simple path with its vertices in distinct old components
creates no cycle. -/
theorem acyclic_sup_path_of_separate {V : Type*} {G H : SimpleGraph V} {a b : V}
    (hG : G.IsAcyclic) (p : H.Walk a b) (hp : p.IsPath)
    (hsep : ∀ u ∈ p.support, ∀ v ∈ p.support, G.Reachable u v → u = v) :
    (G ⊔ fromEdgeSet p.edgeSet).IsAcyclic := by
  induction p with
  | nil => simpa using hG
  | @cons a u b ha q ih =>
    have hs := (Walk.cons_isPath_iff _ _).1 hp
    have htail : (G ⊔ fromEdgeSet q.edgeSet).IsAcyclic := ih hs.1
      (fun x hx y hy h => hsep x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)
    have hdis : ¬ (G ⊔ fromEdgeSet q.edgeSet).Reachable a u := by
      intro hr
      let P := fun x => G.Reachable a x
      have hc : ∀ ⦃x y⦄, (G ⊔ fromEdgeSet q.edgeSet).Adj x y → P x → P y := by
        intro x y hxy hx
        rcases hxy with hxy | hxy
        · exact hx.trans hxy.reachable
        · have hxq : x ∈ q.support := q.fst_mem_support_of_mem_edges (((fromEdgeSet_adj _).mp hxy).1)
          have hax := hsep a (by simp) x (List.mem_cons_of_mem _ hxq) hx
          exact False.elim (hs.2 (hax ▸ hxq))
      have hau : G.Reachable a u := reachable_preserves P hc hr Reachable.rfl
      have haq := hsep a (by simp) u (List.mem_cons_of_mem _ q.start_mem_support) hau
      exact ha.ne haq
    rw [Walk.edgeSet_cons, ← Set.singleton_union, fromEdgeSet_union]
    simpa only [edge, sup_left_comm, sup_comm, sup_assoc, Set.singleton_union] using
      (acyclic_sup_edge_of_not_reachable htail hdis)

end ArborealGas
