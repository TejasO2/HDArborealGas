import ArborealGas.Torus

/-! # Inserting and deleting ghost edges -/

namespace ArborealGas

open SimpleGraph
open scoped BigOperators

variable {V : Type*}

/-- Build the graph with the given bulk edges and the specified ghost edges. -/
def setGhostMarks (G : SimpleGraph V) (M : Finset V) : SimpleGraph (Option V) where
  Adj
    | some a, some b => G.Adj a b
    | some a, none => a ∈ M
    | none, some a => a ∈ M
    | none, none => False
  symm := by
    intro a b h
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact G.symm h
  loopless a := by
    cases a
    · exact id
    · exact G.loopless _

@[simp] theorem bulk_setGhostMarks (G : SimpleGraph V) (M : Finset V) :
    torusBulk (setGhostMarks G M) = G := rfl

@[simp] theorem adj_setGhostMarks (G : SimpleGraph V) (M : Finset V) (a : V) :
    (setGhostMarks G M).Adj (some a) none ↔ a ∈ M := Iff.rfl

/-- The finite set of occupied ghost edges, identified by their bulk endpoints. -/
noncomputable def ghostMarks [Fintype V] (G : SimpleGraph (Option V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun a => G.Adj (some a) none)

@[simp] theorem mem_ghostMarks [Fintype V] {G : SimpleGraph (Option V)} {a : V} :
    a ∈ ghostMarks G ↔ G.Adj (some a) none := by
  classical
  simp [ghostMarks]

@[simp] theorem setGhostMarks_bulk_marks [Fintype V] (G : SimpleGraph (Option V)) :
    setGhostMarks (torusBulk G) (ghostMarks G) = G := by
  ext a b
  cases a <;> cases b
  · exact ⟨False.elim, G.loopless _⟩
  · simpa [setGhostMarks] using adj_comm (G := G) (u := some _) (v := none)
  · exact mem_ghostMarks
  · rfl

@[simp] theorem ghostMarks_setGhostMarks [Fintype V] (G : SimpleGraph V) (M : Finset V) :
    ghostMarks (setGhostMarks G M) = M := by ext a; simp

/-- The bulk graph embeds into the enlarged graph. -/
def bulkEmbedding (G : SimpleGraph (Option V)) : torusBulk G ↪g G :=
  SimpleGraph.Embedding.comap ⟨some, Option.some_injective V⟩ G

private theorem eligible_bulk_walk {G : SimpleGraph (Option V)}
    {u v : Option V} (p : G.Walk u v) (h : none ∉ p.support) :
    ∀ a b, ∀ (ha : u = some a) (hb : v = some b),
      ∃ q : (torusBulk G).Walk a b,
        q.map (bulkEmbedding G).toHom = p.copy ha hb := by
  induction p with
  | nil =>
    intro a b ha hb
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst b
    cases ha
    exact ⟨.nil, rfl⟩
  | @cons u w v q p ih =>
    intro a b ha hb
    subst u
    cases w with
    | none =>
      exact (h (by simp [SimpleGraph.Walk.support_cons])).elim
    | some c =>
      obtain ⟨w, hw⟩ := ih (fun he => h (by simp [SimpleGraph.Walk.support_cons, he])) c b rfl hb
      subst v
      have e : (torusBulk G).Adj a c := q
      refine ⟨.cons e w, ?_⟩
      change w.map (bulkEmbedding G).toHom = p at hw
      change SimpleGraph.Walk.cons q (w.map (bulkEmbedding G).toHom) =
        SimpleGraph.Walk.cons q p
      rw [hw]

private theorem last_mark_of_path {G : SimpleGraph (Option V)} {a : V}
    (p : G.Walk (some a) none) (hp : p.IsPath) :
    ∃ (b : V) (q : (torusBulk G).Walk a b) (hmark : G.Adj (some b) none),
      p = (q.map (bulkEmbedding G).toHom).concat hmark := by
  have hex : ∃ (w : Option V) (q : G.Walk (some a) w) (hw : G.Adj w none), p = q.concat hw := by
    have hrev : p = p.reverse.reverse := (SimpleGraph.Walk.reverse_reverse p).symm
    cases he : p.reverse with
    | cons hw q =>
      refine ⟨_, q.reverse, hw.symm, ?_⟩
      rw [he, SimpleGraph.Walk.reverse_cons] at hrev
      exact hrev
  obtain ⟨w, q, hw, rfl⟩ := hex
  cases w with
  | none => exact (G.loopless _ hw).elim
  | some b =>
    have hn : none ∉ q.support := by
      have hn := hp.support_nodup
      rw [SimpleGraph.Walk.support_concat, List.concat_eq_append, List.nodup_append] at hn
      exact fun he => hn.2.2 he (by simp)
    obtain ⟨r, hr⟩ := eligible_bulk_walk q hn a b rfl rfl
    change r.map (bulkEmbedding G).toHom = q at hr
    exact ⟨b, r, hw, congrArg (fun w => w.concat hw) hr.symm⟩

/-- Choosing at most one ghost edge per component produces an acyclic enlarged graph. -/
theorem isAcyclic_setGhostMarks (G : SimpleGraph V) (M : Finset V)
    (hG : G.IsAcyclic)
    (hM : ∀ ⦃a b⦄, a ∈ M → b ∈ M → G.Reachable a b → a = b) :
    (setGhostMarks G M).IsAcyclic := by
  let H := setGhostMarks G M
  intro v p hp
  classical
  by_cases hv : none ∈ p.support
  · have hcycle : (p.rotate hv).IsCycle := hp.rotate hv
    generalize hq : p.rotate hv = q at hcycle
    cases q with
    | nil => exact hcycle.not_of_nil
    | @cons _ w _ hadj q =>
      cases w with
      | none => exact H.loopless _ hadj
      | some a =>
        obtain ⟨hpath, hedge⟩ := (SimpleGraph.Walk.cons_isCycle_iff q hadj).mp hcycle
        obtain ⟨b, r, hr, hqr⟩ := last_mark_of_path q hpath
        have hab : a = b := hM hadj hr r.reachable
        subst b
        apply hedge
        rw [hqr, SimpleGraph.Walk.edges_concat]
        have he : s(none, some a) = s(some a, (none : Option V)) := Sym2.eq_swap
        rw [he]
        rw [List.concat_eq_append]
        refine List.mem_append.mpr (Or.inr ?_)
        change s(some a, (none : Option V)) ∈ [s(some a, (none : Option V))]
        exact List.mem_cons_self
  · cases v with
    | none => exact hv p.start_mem_support
    | some a =>
      obtain ⟨q, hq⟩ := eligible_bulk_walk p hv a a rfl rfl
      apply hG q
      change q.map (bulkEmbedding H).toHom = p at hq
      have hp' : (q.map (bulkEmbedding H).toHom).IsCycle := hq.symm ▸ hp
      exact (SimpleGraph.Walk.map_isCycle_iff_of_injective (bulkEmbedding H).injective).mp hp'

/-- The unmarked event can be written solely in terms of the bulk graph and the mark set. -/
theorem unmarked_setGhostMarks (G : SimpleGraph V) (M : Finset V) (a : V) :
    torusUnmarked (setGhostMarks G M) a ↔ ∀ b ∈ M, ¬ G.Reachable a b := by
  simp only [torusUnmarked, bulk_setGhostMarks, adj_setGhostMarks]
  exact ⟨fun h _ hb ha => h _ ha hb, fun h _ ha hb => h _ hb ha⟩

end ArborealGas
