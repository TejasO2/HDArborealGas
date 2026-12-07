import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Graph lemmas for cutting an oriented path edge. -/

namespace ArborealGas

open SimpleGraph
open scoped Sym2

theorem delete_not_reachable {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u v : V} (h : G.Adj u v) :
    ¬ (G.deleteEdges {s(u,v)}).Reachable u v :=
  (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG h)).2

theorem delete_reachable_of_not_mem {V : Type*} {G : SimpleGraph V}
    {a b u v : V} (p : G.Walk a b) (h : s(u,v) ∉ p.edges) :
    (G.deleteEdges {s(u,v)}).Reachable a b :=
  reachable_delete_edges_iff_exists_walk.mpr ⟨p, h⟩

theorem delete_reachable_sides {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsTrail) (e : G.Dart) (he : e ∈ p.darts) :
    (G.deleteEdges {e.edge}).Reachable a e.fst ∧
      (G.deleteEdges {e.edge}).Reachable e.snd b := by
  induction p with
  | nil => simp at he
  | @cons a c b hac q ih =>
    have hn := hp.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp he with heq | heq
    · subst e
      exact ⟨Reachable.rfl, delete_reachable_of_not_mem q hn.1⟩
    · obtain ⟨hl,hr⟩ := ih ((Walk.isTrail_def q).mpr hn.2) heq
      have hh : (G.deleteEdges {e.edge}).Adj a c := by
        rw [deleteEdges_adj]
        refine ⟨hac, ?_⟩
        simp only [Set.mem_singleton_iff]
        intro h
        exact hn.1 (h.symm ▸ List.mem_map.mpr ⟨e, heq, rfl⟩)
      exact ⟨hh.reachable.trans hl, hr⟩

theorem dart_of_edge_mem {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (p : G.Walk a b) (he : s(u,v) ∈ p.edges) :
    ∃ e ∈ p.darts, (e.fst = u ∧ e.snd = v) ∨ (e.fst = v ∧ e.snd = u) := by
  obtain ⟨e, hm, heq⟩ := List.mem_map.mp he
  exact ⟨e, hm, Sym2.eq_iff.mp heq⟩

theorem acyclic_singleton_graph {V : Type*} (u v : V) :
    (SimpleGraph.fromEdgeSet {s(u,v)}).IsAcyclic := by
  apply isAcyclic_iff_forall_edge_isBridge.mpr
  intro e he
  have heq : e = s(u,v) := by
    have h := edgeSet_fromEdgeSet (s := ({s(u,v)} : Set (Sym2 V)))
    rw [h] at he
    exact he.1
  subst e
  rw [isBridge_iff]
  exact ⟨he, by simpa using ((mem_edgeSet _).mp he).ne⟩

end ArborealGas
