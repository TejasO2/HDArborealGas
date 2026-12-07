import ArborealGas.CutGraph

/-!
# Contraction in labelled forests

Edge labels are preserved when the endpoints of an occupied edge are
identified. Admissibility includes the absence of loops and parallel edges.
The characterization by deleting a single label retains these constraints
through the contraction.
-/

namespace ArborealGas

open Classical SimpleGraph Set
open scoped Sym2

variable {V L : Type*}

/-- The simple graph underlying a collection of labelled edges. -/
def labelledGraph (endpoint : L → Sym2 V) (A : Set L) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (endpoint '' A)

/-- The selected labelled edges form a forest, with no loops or parallel edges. -/
def labelledForest (endpoint : L → Sym2 V) (A : Set L) : Prop :=
  (∀ e ∈ A, ¬ (endpoint e).IsDiag) ∧ A.InjOn endpoint ∧
    (labelledGraph endpoint A).IsAcyclic

private theorem ends_as_pair (e : Sym2 V) : ∃ x y, e = s(x,y) := by
  induction e using Sym2.ind
  exact ⟨_, _, rfl⟩

private theorem labelledGraph_adj_iff {p : L → Sym2 V} {A : Set L} {x y : V} :
    (labelledGraph p A).Adj x y ↔ (∃ e ∈ A, p e = s(x,y)) ∧ x ≠ y :=
  SimpleGraph.fromEdgeSet_adj _

private theorem labelledGraph_edge_mem_image {p : L → Sym2 V} {A : Set L} {e : Sym2 V}
    (he : e ∈ (labelledGraph p A).edgeSet) : e ∈ p '' A := by
  rw [labelledGraph, SimpleGraph.edgeSet_fromEdgeSet] at he
  exact he.1

/-- A labelled forest is precisely a collection in which deleting any label
separates that label's endpoints. This tests loops and parallel edges as well
as cycles in the underlying simple graph. -/
theorem labelledForest_iff_delete_unreachable (p : L → Sym2 V) (A : Set L) :
    labelledForest p A ↔ ∀ e ∈ A, ∀ x y, p e = s(x,y) →
      ¬ (labelledGraph p (A \ {e})).Reachable x y := by
  constructor
  · rintro ⟨hNoLoop, hInj, hForest⟩ e he x y hp hReach
    have hne : x ≠ y := fun h => hNoLoop e he (hp ▸ Sym2.mk_isDiag_iff.mpr h)
    have hAdj : (labelledGraph p A).Adj x y :=
      labelledGraph_adj_iff.mpr ⟨⟨e, he, hp⟩, hne⟩
    apply delete_not_reachable hForest hAdj
    apply hReach.mono
    intro u v huv
    obtain ⟨⟨e', he', hp'⟩, huv'⟩ := labelledGraph_adj_iff.mp huv
    refine SimpleGraph.deleteEdges_adj.mpr
      ⟨labelledGraph_adj_iff.mpr ⟨⟨e', he'.1, hp'⟩, huv'⟩, ?_⟩
    intro hPair
    exact he'.2 (hInj he'.1 he (hp'.trans (hPair.trans hp.symm)))
  · intro h
    have hNe (e : L) (he : e ∈ A) (x y : V) (hp : p e = s(x,y)) : x ≠ y := by
      rintro rfl
      exact h e he x x hp .rfl
    refine ⟨?_, ?_, ?_⟩
    · intro e he hDiag
      obtain ⟨x, y, hp⟩ := ends_as_pair (p e)
      exact hNe e he x y hp (Sym2.mk_isDiag_iff.mp (hp ▸ hDiag))
    · intro e he e' he' heq
      by_contra hne
      obtain ⟨x, y, hp⟩ := ends_as_pair (p e)
      have hAdj : (labelledGraph p (A \ {e})).Adj x y :=
        labelledGraph_adj_iff.mpr
          ⟨⟨e', ⟨he', fun hEq => hne hEq.symm⟩, heq.symm.trans hp⟩, hNe e he x y hp⟩
      exact h e he x y hp hAdj.reachable
    · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
      intro x y hxy
      obtain ⟨⟨e, he, hp⟩, _⟩ := labelledGraph_adj_iff.mp hxy
      apply SimpleGraph.isBridge_iff.mpr
      refine ⟨hxy, fun hReach => h e he x y hp (hReach.mono ?_)⟩
      intro u v huv
      obtain ⟨hAdj, hNePair⟩ := SimpleGraph.deleteEdges_adj.mp huv
      obtain ⟨⟨e', he', hp'⟩, hne⟩ := labelledGraph_adj_iff.mp hAdj
      refine labelledGraph_adj_iff.mpr ⟨⟨e', ⟨he', ?_⟩, hp'⟩, hne⟩
      rintro rfl
      exact hNePair (hp'.symm.trans hp)

/-- The map identifying `v` with `u` and fixing all other vertices. -/
noncomputable def collapseVertex (u v x : V) : V := if x = v then u else x

@[simp] theorem collapseVertex_right (u v : V) : collapseVertex u v v = u := by
  simp [collapseVertex]

@[simp] theorem collapseVertex_left (u v : V) : collapseVertex u v u = u := by
  simp [collapseVertex]

private theorem reachable_map_of_reachable_adj {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {f : V → W} (hAdj : ∀ x y, G.Adj x y → H.Reachable (f x) (f y))
    {x y : V} (hReach : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨w⟩ := hReach
  induction w with
  | nil => exact .rfl
  | cons h p ih => exact (hAdj _ _ h).trans ih

private theorem reachable_labelledGraph_if_edges {p : L → Sym2 V} {A : Set L} {x y : V}
    (h : ∃ e ∈ A, p e = s(x,y)) : (labelledGraph p A).Reachable x y := by
  by_cases hxy : x = y
  · subst y
    exact .rfl
  · exact (labelledGraph_adj_iff.mpr ⟨h, hxy⟩).reachable

/-- After contracting a retained edge, reachability of the images agrees with
reachability in the original labelled graph with that edge present. -/
theorem reachable_contracted_labelledGraph_iff (p : L → Sym2 V) (A : Set L)
    {f : L} {u v x y : V} (hf : p f = s(u,v)) :
    (labelledGraph (fun e => (p e).map (collapseVertex u v)) A).Reachable
      (collapseVertex u v x) (collapseVertex u v y) ↔
    (labelledGraph p (A ∪ {f})).Reachable x y := by
  let g := collapseVertex u v
  let H := labelledGraph p (A ∪ {f})
  let K := labelledGraph (fun e => (p e).map g) A
  have hSame (z : V) : H.Reachable z (g z) := by
    by_cases hz : z = v
    · subst z
      have hr : H.Reachable u v := reachable_labelledGraph_if_edges ⟨f, Or.inr rfl, hf⟩
      simpa [g] using hr.symm
    · simpa [g, collapseVertex, hz] using (SimpleGraph.Reachable.rfl : H.Reachable z z)
  change K.Reachable (g x) (g y) ↔ H.Reachable x y
  constructor
  · intro h
    have hAdj (a b : V) (hab : K.Adj a b) : H.Reachable a b := by
      obtain ⟨⟨e, he, hMap⟩, _⟩ := labelledGraph_adj_iff.mp hab
      obtain ⟨z, w, hEnds⟩ := ends_as_pair (p e)
      have h0 := reachable_labelledGraph_if_edges (p := p) (A := A ∪ {f})
        ⟨e, Or.inl he, hEnds⟩
      have h1 : H.Reachable (g z) (g w) := (hSame z).symm.trans (h0.trans (hSame w))
      rw [hEnds] at hMap
      change s(g z,g w) = s(a,b) at hMap
      rcases Sym2.eq_iff.mp hMap with ⟨hZa, hWb⟩ | ⟨hZb, hWa⟩
      · rwa [hZa, hWb] at h1
      · rw [hZb, hWa] at h1
        exact h1.symm
    have hMid : H.Reachable (g x) (g y) :=
      reachable_map_of_reachable_adj (f := id) hAdj h
    exact (hSame x).trans (hMid.trans (hSame y).symm)
  · intro h
    apply reachable_map_of_reachable_adj (f := g) _ h
    intro a b hab
    obtain ⟨⟨e, he, hp⟩, _⟩ := labelledGraph_adj_iff.mp hab
    rcases he with he | he
    · apply reachable_labelledGraph_if_edges
      exact ⟨e, he, by rw [hp]; rfl⟩
    · have heq : e = f := he
      subst e
      have hEnds : s(u,v) = s(a,b) := hf.symm.trans hp
      rcases Sym2.eq_iff.mp hEnds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simpa [g] using (SimpleGraph.Reachable.rfl : K.Reachable u u)

private theorem remove_other_then_add_eq {A : Set L} {f e : L} (hf : f ∈ A) (hef : e ≠ f) :
    (A \ {f}) \ {e} ∪ {f} = A \ {e} := by
  ext z
  by_cases hz : z = f
  · subst z
    simp [hf, hef.symm]
  · simp [hz]

private theorem contracted_edge_is_bridge {p : L → Sym2 V} {A : Set L} {f : L} {u v : V}
    (hf : f ∈ A) (hEnd : p f = s(u,v)) (hDistinct : u ≠ v)
    (hOther : ∀ e ∈ A, e ≠ f → ∀ x y, p e = s(x,y) →
      ¬ (labelledGraph p (A \ {e})).Reachable x y) :
    ¬ (labelledGraph p (A \ {f})).Reachable u v := by
  intro hReach
  obtain ⟨q⟩ := hReach
  obtain ⟨w, hw⟩ := q.toPath
  cases w with
  | nil => exact hDistinct rfl
  | @cons _ b _ hub w =>
    obtain ⟨⟨e, he, hp⟩, _⟩ := labelledGraph_adj_iff.mp hub
    have hNoEdge : s(u,b) ∉ w.edges := by
      have hNodup := hw.isTrail.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hNodup
      exact hNodup.1
    let H := labelledGraph p (A \ {e})
    have hTail : H.Reachable b v := by
      refine ⟨w.transfer H fun z hz => ?_⟩
      obtain ⟨e', he', hp'⟩ := labelledGraph_edge_mem_image (w.edges_subset_edgeSet hz)
      have hne : e' ≠ e := by
        rintro rfl
        exact hNoEdge ((hp'.symm.trans hp) ▸ hz)
      change z ∈ (labelledGraph p (A \ {e})).edgeSet
      rw [labelledGraph, SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨⟨e', ⟨he'.1, hne⟩, hp'⟩, ?_⟩
      exact SimpleGraph.not_isDiag_of_mem_edgeSet _ (w.edges_subset_edgeSet hz)
    have hJoined : H.Reachable u v :=
      reachable_labelledGraph_if_edges ⟨f, ⟨hf, (show e ≠ f from he.2).symm⟩, hEnd⟩
    exact hOther e he.1 he.2 u b hp (hJoined.trans hTail.symm)

/-- Contracting a selected edge with distinct endpoints preserves and reflects
admissibility of all remaining labelled edges. -/
theorem labelledForest_contract_iff (p : L → Sym2 V) (A : Set L) {f : L} {u v : V}
    (hf : f ∈ A) (hEnd : p f = s(u,v)) (hDistinct : u ≠ v) :
    labelledForest (fun e => (p e).map (collapseVertex u v)) (A \ {f}) ↔
      labelledForest p A := by
  rw [labelledForest_iff_delete_unreachable, labelledForest_iff_delete_unreachable]
  let g := collapseVertex u v
  constructor
  · intro h
    have hOther (e : L) (he : e ∈ A) (hef : e ≠ f) (x y : V) (hp : p e = s(x,y)) :
        ¬ (labelledGraph p (A \ {e})).Reachable x y := by
      intro hReach
      have hCtr := (reachable_contracted_labelledGraph_iff p ((A \ {f}) \ {e}) hEnd
        (x := x) (y := y)).mpr (by rwa [remove_other_then_add_eq hf hef])
      exact h e ⟨he, hef⟩ (g x) (g y) (by rw [hp]; rfl) hCtr
    intro e he x y hp
    by_cases hef : e = f
    · subst e
      have hBridge := contracted_edge_is_bridge hf hEnd hDistinct (fun e he hef => hOther e he hef)
      rcases Sym2.eq_iff.mp (hEnd.symm.trans hp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hBridge
      · exact fun hReach => hBridge hReach.symm
    · exact hOther e he hef x y hp
  · intro h e he x y hp hReach
    obtain ⟨a, b, hEnds⟩ := ends_as_pair (p e)
    rw [hEnds] at hp
    change s(g a,g b) = s(x,y) at hp
    have hBad : (labelledGraph p ((A \ {f}) \ {e} ∪ {f})).Reachable a b := by
      apply (reachable_contracted_labelledGraph_iff p ((A \ {f}) \ {e}) hEnd).mp
      change (labelledGraph (fun l => (p l).map g) ((A \ {f}) \ {e})).Reachable (g a) (g b)
      rcases Sym2.eq_iff.mp hp with ⟨hAx, hBy⟩ | ⟨hAy, hBx⟩
      · rwa [hAx, hBy]
      · rw [hAy, hBx]
        exact hReach.symm
    rw [remove_other_then_add_eq hf (show e ≠ f from he.2)] at hBad
    exact h e he.1 a b hEnds hBad

/-- Identify every vertex in `S` with the same root `u`. -/
noncomputable def collapseVertices (u : V) (S : Finset V) (x : V) : V :=
  if x ∈ S then u else x

@[simp] theorem collapseVertices_root (u : V) (S : Finset V) : collapseVertices u S u = u := by
  simp [collapseVertices]

private theorem collapseVertex_comp_collapseVertices (u a : V) (S : Finset V) :
    collapseVertex u a ∘ collapseVertices u S = collapseVertices u (insert a S) := by
  funext x
  by_cases hxa : x = a
  · subst x
    by_cases ha : a ∈ S <;> simp [Function.comp_def, collapseVertices, collapseVertex, ha]
  · by_cases hx : x ∈ S <;> simp [Function.comp_def, collapseVertices, collapseVertex, hx, hxa]

/-- Simultaneous contraction of a selected star. The root is not a leaf and
every leaf label has the specified endpoints. The contraction keeps the
remaining edge labels even when their new unordered endpoints agree. -/
theorem labelledForest_contract_star_iff (p : L → Sym2 V) (A : Set L) (u : V)
    (S : Finset V) (label : V → L) (hu : u ∉ S)
    (hMem : ∀ a ∈ S, label a ∈ A) (hEnds : ∀ a ∈ S, p (label a) = s(u,a)) :
    labelledForest (fun e => (p e).map (collapseVertices u S)) (A \ label '' ↑S) ↔
      labelledForest p A := by
  induction S using Finset.induction_on with
  | empty =>
    have hId : collapseVertices u (∅ : Finset V) = id := by
      funext x
      simp [collapseVertices]
    simp [hId, Sym2.map_id']
  | @insert a S ha ih =>
    have huS : u ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
    have hua : u ≠ a := fun h => hu (Finset.mem_insert.mpr (Or.inl h))
    have haEnd := hEnds a (Finset.mem_insert_self a S)
    have hMemS (b : V) (hb : b ∈ S) := hMem b (Finset.mem_insert_of_mem hb)
    have hEndS (b : V) (hb : b ∈ S) := hEnds b (Finset.mem_insert_of_mem hb)
    have haMem : label a ∈ A \ label '' (↑S : Set V) := by
      refine ⟨hMem a (Finset.mem_insert_self a S), ?_⟩
      rintro ⟨b, hb, hba⟩
      have hPair : s(u,b) = s(u,a) := (hEndS b hb).symm.trans ((congrArg p hba).trans haEnd)
      rcases Sym2.eq_iff.mp hPair with h | h
      · exact ha (h.2 ▸ hb)
      · exact hua h.1
    have hNewEnd : (p (label a)).map (collapseVertices u S) = s(u,a) := by
      rw [haEnd]
      change s(collapseVertices u S u, collapseVertices u S a) = s(u,a)
      simp [ha, collapseVertices]
    have hLabels : (A \ label '' (↑S : Set V)) \ {label a} =
        A \ label '' (↑(insert a S) : Set V) := by
      ext e
      simp only [Finset.coe_insert, Set.image_insert_eq, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have hEndpoints : (fun e => ((p e).map (collapseVertices u S)).map (collapseVertex u a)) =
        (fun e => (p e).map (collapseVertices u (insert a S))) := by
      funext e
      rw [Sym2.map_map, collapseVertex_comp_collapseVertices]
    rw [← hLabels, ← hEndpoints]
    exact (labelledForest_contract_iff _ _ haMem hNewEnd hua).trans (ih huS hMemS hEndS)

/-- The vertices that are endpoints of at least one selected label. -/
def labelledVertices (p : L → Sym2 V) (A : Set L) : Set V :=
  {x | ∃ e ∈ A, ∃ y, p e = s(x,y)}

private theorem map_labelledGraph_reachable {W : Type*} (p : L → Sym2 V) (A : Set L)
    (f : V → W) {x y : V} (h : (labelledGraph p A).Reachable x y) :
    (labelledGraph (fun e => (p e).map f) A).Reachable (f x) (f y) := by
  apply reachable_map_of_reachable_adj (f := f) _ h
  intro a b hab
  obtain ⟨⟨e, he, hp⟩, _⟩ := labelledGraph_adj_iff.mp hab
  exact reachable_labelledGraph_if_edges ⟨e, he, congrArg (Sym2.map f) hp⟩

/-- Relabelling the vertices preserves labelled admissibility whenever the
relabelling is injective on vertices used by the selected edges. -/
theorem labelledForest_map_iff_of_injOn {W : Type*} (p : L → Sym2 V) (A : Set L)
    (f : V → W) (hF : (labelledVertices p A).InjOn f) :
    labelledForest (fun e => (p e).map f) A ↔ labelledForest p A := by
  rw [labelledForest_iff_delete_unreachable, labelledForest_iff_delete_unreachable]
  constructor
  · intro h e he x y hp hr
    exact h e he (f x) (f y) (congrArg (Sym2.map f) hp) (map_labelledGraph_reachable p (A \ {e}) f hr)
  · intro h e he x y hp hr
    obtain ⟨a, b, hab⟩ := ends_as_pair (p e)
    have ha : a ∈ labelledVertices p A := ⟨e, he, b, hab⟩
    have hb : b ∈ labelledVertices p A := ⟨e, he, a, hab.trans Sym2.eq_swap⟩
    let back (z : W) : V := if h : ∃ v ∈ labelledVertices p A, f v = z then h.choose else a
    have hBack {v : V} (hv : v ∈ labelledVertices p A) : back (f v) = v := by
      have hex : ∃ w ∈ labelledVertices p A, f w = f v := ⟨v, hv, rfl⟩
      simp only [back, dif_pos hex]
      exact hF hex.choose_spec.1 hv hex.choose_spec.2
    have hMap (l : L) (hl : l ∈ A) : ((p l).map f).map back = p l := by
      obtain ⟨u, v, huv⟩ := ends_as_pair (p l)
      rw [huv]
      change s(back (f u), back (f v)) = s(u,v)
      rw [hBack ⟨l, hl, v, huv⟩, hBack ⟨l, hl, u, huv.trans Sym2.eq_swap⟩]
    have hGraph : labelledGraph (fun l => ((p l).map f).map back) (A \ {e}) =
        labelledGraph p (A \ {e}) := by
      unfold labelledGraph
      congr 1
      ext edge
      constructor
      · rintro ⟨l, hl, hp'⟩
        exact ⟨l, hl, (hMap l hl.1).symm.trans hp'⟩
      · rintro ⟨l, hl, hp'⟩
        exact ⟨l, hl, (hMap l hl.1).trans hp'⟩
    have hPair : s(f a,f b) = s(x,y) := (congrArg (Sym2.map f) hab).symm.trans hp
    have hReach : (labelledGraph (fun e => (p e).map f) (A \ {e})).Reachable (f a) (f b) := by
      rcases Sym2.eq_iff.mp hPair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · rwa [ha', hb']
      · rw [ha', hb']
        exact hr.symm
    have hBad := map_labelledGraph_reachable (fun e => (p e).map f) (A \ {e}) back hReach
    rw [hGraph, hBack ha, hBack hb] at hBad
    exact h e he a b hab hBad

/-- Endpoints of unselected labels do not enter admissibility. -/
theorem labelledForest_congrOn {p q : L → Sym2 V} {A : Set L}
    (hEnds : ∀ e ∈ A, p e = q e) : labelledForest p A ↔ labelledForest q A := by
  have hImage : p '' A = q '' A := Set.image_congr hEnds
  unfold labelledForest labelledGraph
  rw [hImage]
  constructor
  · rintro ⟨hLoop, hInject, hForest⟩
    refine ⟨fun e he => ?_, fun e he l hl heq => ?_, hForest⟩
    · simpa [← hEnds e he] using hLoop e he
    · exact hInject he hl (by rwa [hEnds e he, hEnds l hl])
  · rintro ⟨hLoop, hInject, hForest⟩
    refine ⟨fun e he => ?_, fun e he l hl heq => ?_, hForest⟩
    · simpa [hEnds e he] using hLoop e he
    · exact hInject he hl (by rwa [← hEnds e he, ← hEnds l hl])

end ArborealGas
