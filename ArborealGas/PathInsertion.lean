import ArborealGas.GibbsSpecification
import ArborealGas.Paths
import ArborealGas.EventLemmas
import ArborealGas.LatticePath

/-!
# Path expansions for the wired Gibbs law

Delete the prescribed path edges before reading the boundary condition. If all
path vertices then belong to distinct finite components, the prescribed paths
remain disjoint simple paths in the graph of wired classes. The full and empty
interior choices are therefore both admissible. Their local probability ratio
is one factor of `β` per inserted edge.

Conversely, deleting the occupied paths from one or two finite trees separates
their vertices by uniqueness of paths in a forest. This matches the local odds
events to the desired connection events. Summing over the almost surely unique
occupied paths yields the single- and two-tree expansions.
-/
namespace ArborealGas

open Classical MeasureTheory Set
open scoped ENNReal BigOperators Sym2

variable {d : ℕ}
variable {G : SimpleGraph (Lattice d)} {a b : Lattice d}

/-- The support and the edges of a prescribed simple path. -/
noncomputable def prescribedSites (p : G.Path a b) : Finset (Lattice d) := p.1.support.toFinset

noncomputable def prescribedEdges (p : G.Path a b) : Finset (Sym2 (Lattice d)) := p.1.edges.toFinset

theorem card_prescribedEdges (p : G.Path a b) : (prescribedEdges p).card = p.1.length := by
  rw [prescribedEdges, List.toFinset_card_of_nodup p.2.isTrail.edges_nodup,
    SimpleGraph.Walk.length_edges]

/-- All edges of the prescribed path are occupied. -/
def containsPrescribed (p : G.Path a b) : Set (Configuration d) :=
  {ω | p.1.edgeSet ⊆ ω.edgeSet}

theorem measurableSet_containsPrescribed (p : G.Path a b) :
    MeasurableSet (containsPrescribed p) := by
  have heq : containsPrescribed p =
      ⋂ e : ↑(prescribedEdges p), {ω : Configuration d | e.val ∈ ω.edgeSet} := by
    ext ω
    simp [containsPrescribed, prescribedEdges, SimpleGraph.Walk.edgeSet, Set.subset_def]
  rw [heq]
  exact MeasurableSet.iInter (fun e => measurableSet_edgeOccupancy e.val)

private theorem prescribedEdge_fst_mem_sites {p : G.Path a b} {x y : Lattice d}
    (he : s(x, y) ∈ prescribedEdges p) : x ∈ prescribedSites p :=
  List.mem_toFinset.mpr (p.1.fst_mem_support_of_mem_edges (List.mem_toFinset.mp he))

private theorem prescribedEdge_snd_mem_sites {p : G.Path a b} {x y : Lattice d}
    (he : s(x, y) ∈ prescribedEdges p) : y ∈ prescribedSites p :=
  List.mem_toFinset.mpr (p.1.snd_mem_support_of_mem_edges (List.mem_toFinset.mp he))

private theorem prescribedEdges_lattice (p : G.Path a b)
    (hG : ∀ ⦃x y⦄, G.Adj x y → nearestNeighbour x y) :
    ∀ e ∈ prescribedEdges p, IsLatticeEdge e := by
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    exact ⟨x, y, rfl, hG (p.1.adj_of_mem_edges (List.mem_toFinset.mp he))⟩

private theorem exterior_le (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    @LE.le (SimpleGraph (Lattice d)) _ (exteriorConfiguration E ω) ω := ω.deleteEdges_le E

private theorem tree_mono_of_graph_le {ω η : SimpleGraph (Lattice d)} (h : ω ≤ η) (a : Lattice d) :
    tree ω a ⊆ tree η a := by
  intro x hx
  change ω.connectedComponentMk x = ω.connectedComponentMk a at hx
  change η.connectedComponentMk x = η.connectedComponentMk a
  exact SimpleGraph.ConnectedComponent.eq.mpr
    ((SimpleGraph.ConnectedComponent.eq.mp hx).mono h)

private theorem reachable_pathSite {ω : Configuration d} {p : G.Path a b}
    (hocc : ω ∈ containsPrescribed p) {z : Lattice d} (hz : z ∈ prescribedSites p) :
    ω.Reachable a z := by
  let w := p.1.transfer ω hocc
  have hz' : z ∈ w.support := by simpa [w] using List.mem_toFinset.mp hz
  exact ⟨w.takeUntil z hz'⟩

/-- Deleting all prescribed edges separates the vertices of an occupied simple path. -/
theorem prescribedVertices_separated_after_deletion {ω : Configuration d}
    (hω : ω.IsAcyclic) {p : G.Path a b} (hocc : ω ∈ containsPrescribed p)
    {E : Finset (Sym2 (Lattice d))} (hE : prescribedEdges p ⊆ E) :
    (↑(prescribedSites p) : Set (Lattice d)).InjOn (tree (exteriorConfiguration E ω)) := by
  intro x hx y hy hxy
  by_contra hne
  have hExt : (exteriorConfiguration E ω).Reachable x y :=
    (tree_eq_iff_reachable _ _ _).mp hxy
  let w := p.1.transfer ω hocc
  have hx' : x ∈ w.support := by simpa [w] using List.mem_toFinset.mp hx
  have hy' : y ∈ w.support := by simpa [w] using List.mem_toFinset.mp hy
  let via := (w.takeUntil x hx').reverse.append (w.takeUntil y hy')
  let q : ω.Path x y := via.toPath
  let qExt : (exteriorConfiguration E ω).Path x y := hExt.some.toPath
  let qLift : ω.Path x y :=
    ⟨qExt.1.mapLe (exterior_le E ω), (SimpleGraph.Walk.mapLe_isPath (exterior_le E ω)).2 qExt.2⟩
  have hEq : q = qLift := hω.path_unique _ _
  have hpos : 0 < q.1.edges.length := by
    rw [SimpleGraph.Walk.length_edges]
    exact SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hne)
  let e := q.1.edges[0]
  have he : e ∈ q.1.edges := List.getElem_mem hpos
  have heQ : e ∈ via.edges := via.edges_toPath_subset he
  have heW : e ∈ w.edges := by
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse,
      List.mem_reverse] at heQ
    exact heQ.elim (fun h => w.edges_takeUntil_subset hx' h)
      (fun h => w.edges_takeUntil_subset hy' h)
  have heE : e ∈ E := hE (List.mem_toFinset.mpr (by simpa [w] using heW))
  have heLift : e ∈ qExt.1.edges := by
    rw [hEq] at he
    simpa [qLift, SimpleGraph.Walk.edges_map] using he
  have hmiss := qExt.1.edges_subset_edgeSet heLift
  rw [exteriorConfiguration, SimpleGraph.edgeSet_deleteEdges] at hmiss
  exact hmiss.2 heE

private theorem exterior_eq_of_empty {ω : Configuration d} {E : Finset (Sym2 (Lattice d))}
    (h : ω ∈ interiorConfigurationEvent E ∅) : exteriorConfiguration E ω = ω := by
  rw [exteriorConfiguration, SimpleGraph.deleteEdges_eq_self]
  apply Set.disjoint_iff_inter_eq_empty.mpr
  simpa [interiorConfigurationEvent] using h

private theorem interior_full_iff {ω : Configuration d} {E : Finset (Sym2 (Lattice d))} :
    ω ∈ interiorConfigurationEvent E E ↔ (↑E : Set (Sym2 (Lattice d))) ⊆ ω.edgeSet := by
  change ω.edgeSet ∩ ↑E = ↑E ↔ ↑E ⊆ ω.edgeSet
  exact Set.inter_eq_right

private theorem separatedFinite_avoids_edges {ω : Configuration d}
    {S : Finset (Lattice d)} (h : ω ∈ separatedFinite S)
    {E : Finset (Sym2 (Lattice d))}
    (hEnds : ∀ x y, s(x, y) ∈ E → x ∈ S ∧ y ∈ S) :
    ω ∈ interiorConfigurationEvent E ∅ := by
  simp only [interiorConfigurationEvent, Set.mem_setOf_eq, Finset.coe_empty]
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    rintro ⟨hxy, he⟩
    have hAdj : ω.Adj x y := hxy
    have hEnds' := hEnds x y he
    exact hAdj.ne (h.2 hEnds'.1 hEnds'.2
      ((tree_eq_iff_reachable _ _ _).mpr hAdj.reachable))

private theorem measurableSet_exterior_separated (E : Finset (Sym2 (Lattice d)))
    (S : Finset (Lattice d)) :
    MeasurableSet[exteriorMeasurableSpace E] (exteriorConfiguration E ⁻¹' separatedFinite S) :=
  measurable_exteriorConfiguration E (measurableSet_separatedFinite S)


private theorem reachable_mem_of_closed {H : SimpleGraph (Lattice d)} {S : Set (Lattice d)}
    (hClosed : ∀ ⦃x y⦄, H.Adj x y → x ∈ S → y ∈ S) {a b : Lattice d}
    (h : H.Reachable a b) (ha : a ∈ S) : b ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons h p ih => exact ih (hClosed h ha)

private def componentUnion (ω : Configuration d) (S : Finset (Lattice d)) : Set (Lattice d) :=
  ⋃ x : ↑S, tree ω x.val

private theorem mem_componentUnion {ω : Configuration d} {S : Finset (Lattice d)}
    {x : Lattice d} :
    x ∈ componentUnion ω S ↔ ∃ i ∈ S, ω.Reachable i x := by
  simp only [componentUnion, Set.mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨i, hi, h⟩
    have he : ω.connectedComponentMk x = ω.connectedComponentMk i := h
    exact ⟨i, hi, (SimpleGraph.ConnectedComponent.eq.mp he).symm⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, SimpleGraph.ConnectedComponent.eq.mpr h.symm⟩

private theorem tree_subset_componentUnion_of_insertion {ω : Configuration d}
    {E : Finset (Sym2 (Lattice d))} {S T : Finset (Lattice d)} {x : Lattice d}
    (hx : x ∈ S) (hST : S ⊆ T)
    (hsep : exteriorConfiguration E ω ∈ separatedFinite T)
    (hEnds : ∀ a b, s(a, b) ∈ E → a ∈ T)
    (hWithin : ∀ a b, s(a, b) ∈ E → a ∈ S → b ∈ S) :
    tree ω x ⊆ componentUnion (exteriorConfiguration E ω) S := by
  intro y hy
  have hr : ω.Reachable x y :=
    (SimpleGraph.ConnectedComponent.eq.mp (show ω.connectedComponentMk y =
      ω.connectedComponentMk x from hy)).symm
  apply reachable_mem_of_closed _ hr (mem_componentUnion.mpr ⟨x, hx, .rfl⟩)
  intro a b hab ha
  obtain ⟨i, hi, hir⟩ := mem_componentUnion.mp ha
  by_cases he : s(a, b) ∈ E
  · have hai : a = i := hsep.2 (hEnds a b he) (hST hi)
      ((tree_eq_iff_reachable _ _ _).mpr hir.symm)
    exact mem_componentUnion.mpr ⟨b, hWithin _ _ he (hai ▸ hi), .rfl⟩
  · exact mem_componentUnion.mpr ⟨i, hi, hir.trans
      ((SimpleGraph.deleteEdges_adj.mpr ⟨hab, he⟩ :
        (exteriorConfiguration E ω).Adj a b).reachable)⟩

private theorem componentUnion_finite {ω : Configuration d} {S T : Finset (Lattice d)}
    (hST : S ⊆ T) (hsep : ω ∈ separatedFinite T) :
    (componentUnion ω S).Finite := by
  classical
  exact Set.finite_iUnion (fun i : ↑S => hsep.1 _ (hST i.property))

private theorem componentUnion_disjoint {ω : Configuration d} {S U : Finset (Lattice d)}
    (hd : Disjoint S U) (h : ω ∈ separatedFinite (S ∪ U)) :
    Disjoint (componentUnion ω S) (componentUnion ω U) := by
  apply Set.disjoint_left.mpr
  intro z hzS hzU
  obtain ⟨i, hi, hzI⟩ := mem_componentUnion.mp hzS
  obtain ⟨j, hj, hzJ⟩ := mem_componentUnion.mp hzU
  have hEq : i = j := h.2 (Finset.mem_union_left U hi) (Finset.mem_union_right S hj)
    ((tree_eq_iff_reachable _ _ _).mpr (hzI.trans hzJ.symm))
  exact (Finset.disjoint_left.mp hd) hi (hEq.symm ▸ hj)

private theorem treeEq_of_support_mem {ω : Configuration d} {p : G.Path a b}
    (hocc : ω ∈ containsPrescribed p) {x : Lattice d} (hx : x ∈ prescribedSites p) :
    tree ω x = tree ω a :=
  ((tree_eq_iff_reachable _ _ _).mpr (reachable_pathSite hocc hx)).symm

/-- A graph whose nonisolated vertices are numbered injectively and whose
edges join consecutive numbers is acyclic. -/
private theorem acyclic_of_numbering {V : Type*} {H : SimpleGraph V}
    (r : V → ℕ) (hr : Set.InjOn r H.support)
    (hstep : ∀ ⦃u v⦄, H.Adj u v → r u + 1 = r v ∨ r v + 1 = r u) :
    H.IsAcyclic := by
  classical
  have hbridge {u v : V} (huv : H.Adj u v) (h : r u + 1 = r v) :
      H.IsBridge s(u, v) := by
    rw [SimpleGraph.isBridge_iff]
    refine ⟨huv, fun ⟨w⟩ => ?_⟩
    have hw {x y} (w : (H \ SimpleGraph.fromEdgeSet {s(u, v)}).Walk x y) :
        r x ≤ r u → r y ≤ r u := by
      induction w with
      | nil => exact id
      | @cons x y z hx w ih =>
        intro hlow
        change H.Adj x y ∧ ¬ (SimpleGraph.fromEdgeSet {s(u, v)}).Adj x y at hx
        apply ih
        by_contra! hhigh
        have hxy := hstep hx.1
        have hrx : r x = r u := by omega
        have hry : r y = r v := by omega
        have hxU : x = u := hr ((H.mem_support).mpr ⟨y, hx.1⟩)
          ((H.mem_support).mpr ⟨v, huv⟩) hrx
        have hyV : y = v := hr ((H.mem_support).mpr ⟨x, hx.1.symm⟩)
          ((H.mem_support).mpr ⟨u, huv.symm⟩) hry
        exact hx.2 ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [hxU, hyV], hx.1.ne⟩)
    have hh := hw w le_rfl
    omega
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  rcases hstep huv with h | h
  · exact hbridge huv h
  · rw [Sym2.eq_swap]
    exact hbridge huv.symm h

private theorem path_edge_idx_step {p : G.Path a b} {x y : Lattice d}
    (he : s(x, y) ∈ p.1.edges) :
    p.1.support.idxOf x + 1 = p.1.support.idxOf y ∨
      p.1.support.idxOf y + 1 = p.1.support.idxOf x := by
  obtain ⟨w, hp⟩ := p
  induction w with
  | nil => simp at he
  | @cons u v z huv w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    obtain ⟨hpw, hnu⟩ := (SimpleGraph.Walk.cons_isPath_iff huv w).mp hp
    simp only [SimpleGraph.Walk.support_cons]
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        rw [List.idxOf_cons_self, List.idxOf_cons_ne w.support huv.ne]
        have hhead : w.support.idxOf y = 0 := by
          rw [w.support_eq_cons, List.idxOf_cons_self]
        simp [hhead]
      · right
        rw [List.idxOf_cons_self, List.idxOf_cons_ne w.support huv.ne]
        have hhead : w.support.idxOf x = 0 := by
          rw [w.support_eq_cons, List.idxOf_cons_self]
        simp [hhead]
    · have hx := w.fst_mem_support_of_mem_edges he
      have hy := w.snd_mem_support_of_mem_edges he
      have hux : u ≠ x := fun h => hnu (h.symm ▸ hx)
      have huy : u ≠ y := fun h => hnu (h.symm ▸ hy)
      rw [List.idxOf_cons_ne _ hux, List.idxOf_cons_ne _ huy]
      have hstep : w.support.idxOf x + 1 = w.support.idxOf y ∨
          w.support.idxOf y + 1 = w.support.idxOf x := ih hpw he
      rcases hstep with h | h
      · left; omega
      · right; omega


private theorem idxOf_map_on {V W : Type*} [DecidableEq V] [DecidableEq W]
    (l : List V) (f : V → W)
    (hm : (l.map f).Nodup) {x : V} (hx : x ∈ l) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  have h := List.idxOf_lt_length_iff.mpr hx
  have h' : l.idxOf x < (l.map f).length := by simpa
  have he : (l.map f)[l.idxOf x] = f x := by simp [List.getElem_idxOf h]
  exact he ▸ List.idxOf_getElem hm (l.idxOf x) h'

private theorem wired_admissible_of_numbered_edges
    {ω : Configuration d} {E : Finset (Sym2 (Lattice d))}
    (l : List (Lattice d)) (hl : l.Nodup)
    (hFin : exteriorConfiguration E ω ∈ separatedFinite l.toFinset)
    (hEnds : ∀ x y, s(x,y) ∈ E → x ∈ l ∧ y ∈ l)
    (hStep : ∀ x y, s(x,y) ∈ E → l.idxOf x + 1 = l.idxOf y ∨ l.idxOf y + 1 = l.idxOf x) :
    wiredAdmissible E E ω := by
  let f := wiredExteriorClass E ω
  letI : BEq (Option (Set (Lattice d))) := instBEqOfDecidableEq
  have hf {x y : Lattice d} (hx : x ∈ l) (hy : y ∈ l) (h : f x = f y) : x = y := by
    have h' := (wiredExteriorClass_eq_iff E ω x y).mp h
    exact hFin.2 (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
      (h'.resolve_right fun hh => hh.1 (hFin.1 x (List.mem_toFinset.mpr hx)))
  have hm : (l.map f).Nodup :=
    hl.map_on (fun _ hx _ hy h => hf hx hy h)
  have hImage {u v : Option (Set (Lattice d))}
      (h : (SimpleGraph.fromEdgeSet (wiredEdgeImage E ω '' (↑E : Set (Sym2 (Lattice d))))).Adj u v) :
      ∃ x y, s(x,y) ∈ E ∧ f x = u ∧ f y = v := by
    obtain ⟨z, hz, he⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp h).1
    induction z using Sym2.ind with
    | _ x y =>
      change s(f x, f y) = s(u, v) at he
      rcases Sym2.eq_iff.mp he with h | h
      · exact ⟨x, y, hz, h.1, h.2⟩
      · refine ⟨y, x, ?_, h.2, h.1⟩
        rwa [Sym2.eq_swap]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      intro h
      change (s(f x,f y)).IsDiag at h
      have hxy := hf (hEnds x y he).1 (hEnds x y he).2 (Sym2.mk_isDiag_iff.mp h)
      rcases hStep x y he with hs | hs <;> simp [hxy] at hs
  · intro e he e' he' hh
    induction e using Sym2.ind with
    | _ x y =>
      induction e' using Sym2.ind with
      | _ x' y' =>
        change s(f x,f y) = s(f x',f y') at hh
        obtain ⟨hx, hy⟩ := hEnds x y he
        obtain ⟨hx', hy'⟩ := hEnds x' y' he'
        rcases Sym2.eq_iff.mp hh with h | h
        · exact Sym2.eq_iff.mpr (.inl ⟨hf hx hx' h.1, hf hy hy' h.2⟩)
        · exact Sym2.eq_iff.mpr (.inr ⟨hf hx hy' h.1, hf hy hx' h.2⟩)
  · apply acyclic_of_numbering (r := fun u => (l.map f).idxOf u)
    · intro u hu v hv h
      obtain ⟨w, hw⟩ := (SimpleGraph.mem_support _).mp hu
      obtain ⟨w', hw'⟩ := (SimpleGraph.mem_support _).mp hv
      obtain ⟨x, y, he, heU, heW⟩ := hImage hw
      obtain ⟨x', y', he', heV, heW'⟩ := hImage hw'
      have hmU : u ∈ l.map f := List.mem_map.mpr ⟨x, (hEnds _ _ he).1, heU⟩
      have hmV : v ∈ l.map f := List.mem_map.mpr ⟨x', (hEnds _ _ he').1, heV⟩
      exact (List.idxOf_inj hmU hmV).mp h
    · intro u v h
      obtain ⟨x, y, he, rfl, rfl⟩ := hImage h
      obtain ⟨hx, hy⟩ := hEnds x y he
      rw [idxOf_map_on l f hm hx, idxOf_map_on l f hm hy]
      exact hStep x y he

private theorem prescribedEnds (p : G.Path a b) :
    ∀ x y, s(x,y) ∈ prescribedEdges p → x ∈ prescribedSites p ∧ y ∈ prescribedSites p :=
  fun _ _ h => ⟨prescribedEdge_fst_mem_sites h, prescribedEdge_snd_mem_sites h⟩

private theorem admissible_prescribed_path (p : G.Path a b) (ω : Configuration d)
    (h : exteriorConfiguration (prescribedEdges p) ω ∈ separatedFinite (prescribedSites p)) :
    wiredAdmissible (prescribedEdges p) (prescribedEdges p) ω :=
  wired_admissible_of_numbered_edges p.1.support p.2.support_nodup h
    (fun _ _ he => ⟨List.mem_toFinset.mp (prescribedEdge_fst_mem_sites he),
      List.mem_toFinset.mp (prescribedEdge_snd_mem_sites he)⟩)
    (fun _ _ he => path_edge_idx_step (List.mem_toFinset.mp he))

private theorem admissible_disjoint_paths {c e : Lattice d}
    (p : G.Path a b) (q : G.Path c e)
    (hd : Disjoint (prescribedSites p) (prescribedSites q)) (ω : Configuration d)
    (h : exteriorConfiguration (prescribedEdges p ∪ prescribedEdges q) ω ∈
      separatedFinite (prescribedSites p ∪ prescribedSites q)) :
    wiredAdmissible (prescribedEdges p ∪ prescribedEdges q) (prescribedEdges p ∪ prescribedEdges q) ω := by
  let l := p.1.support ++ q.1.support
  have hDis : ∀ x ∈ q.1.support, x ∉ p.1.support :=
    fun x hx hp => (Finset.disjoint_left.mp hd)
      (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hx)
  have hNodup : l.Nodup := by
    apply List.nodup_append.mpr
    exact ⟨p.2.support_nodup, q.2.support_nodup, fun x hp hq => hDis x hq hp⟩
  have hSites : l.toFinset = prescribedSites p ∪ prescribedSites q := by
    ext x
    simp [l, prescribedSites]
  refine wired_admissible_of_numbered_edges l hNodup (by rwa [hSites]) ?_ ?_
  · intro x y he
    rcases Finset.mem_union.mp he with hp | hq
    · exact ⟨List.mem_append_left _ (List.mem_toFinset.mp (prescribedEdge_fst_mem_sites hp)),
        List.mem_append_left _ (List.mem_toFinset.mp (prescribedEdge_snd_mem_sites hp))⟩
    · exact ⟨List.mem_append_right _ (List.mem_toFinset.mp (prescribedEdge_fst_mem_sites hq)),
        List.mem_append_right _ (List.mem_toFinset.mp (prescribedEdge_snd_mem_sites hq))⟩
  · intro x y he
    rcases Finset.mem_union.mp he with hp | hq
    · have hx := p.1.fst_mem_support_of_mem_edges (List.mem_toFinset.mp hp)
      have hy := p.1.snd_mem_support_of_mem_edges (List.mem_toFinset.mp hp)
      simpa [l, List.idxOf_append_of_mem hx, List.idxOf_append_of_mem hy] using
        (path_edge_idx_step (p := p) (List.mem_toFinset.mp hp))
    · have hx := q.1.fst_mem_support_of_mem_edges (List.mem_toFinset.mp hq)
      have hy := q.1.snd_mem_support_of_mem_edges (List.mem_toFinset.mp hq)
      dsimp [l]
      rw [List.idxOf_append_of_not_mem (hDis x hx), List.idxOf_append_of_not_mem (hDis y hy)]
      rcases path_edge_idx_step (p := q) (List.mem_toFinset.mp hq) with hs | hs
      · left; omega
      · right; omega


private theorem exterior_empty_event_eq {E : Finset (Sym2 (Lattice d))}
    {S : Finset (Lattice d)} (hEnds : ∀ x y, s(x,y) ∈ E → x ∈ S ∧ y ∈ S) :
    (exteriorConfiguration E ⁻¹' separatedFinite S) ∩ interiorConfigurationEvent E ∅ =
      separatedFinite S := by
  ext ω
  constructor
  · rintro ⟨hExt, hEmpty⟩
    change exteriorConfiguration E ω ∈ separatedFinite S at hExt
    exact (exterior_eq_of_empty hEmpty) ▸ hExt
  · intro hω
    have hEmpty := separatedFinite_avoids_edges hω hEnds
    refine ⟨?_, hEmpty⟩
    change exteriorConfiguration E ω ∈ separatedFinite S
    rwa [exterior_eq_of_empty hEmpty]

private theorem containsPrescribed_iff_full (p : G.Path a b) (ω : Configuration d) :
    ω ∈ containsPrescribed p ↔ ω ∈ interiorConfigurationEvent (prescribedEdges p) (prescribedEdges p) := by
  rw [interior_full_iff]
  exact ⟨fun h _ he => h (List.mem_toFinset.mp he),
    fun h _ he => h (List.mem_toFinset.mpr he)⟩

private theorem start_mem_prescribedSites (p : G.Path a b) : a ∈ prescribedSites p :=
  List.mem_toFinset.mpr p.1.start_mem_support

private theorem end_mem_prescribedSites (p : G.Path a b) : b ∈ prescribedSites p :=
  List.mem_toFinset.mpr p.1.end_mem_support

private theorem finite_of_contained {ω : Configuration d} (p : G.Path a b)
    (hocc : ω ∈ containsPrescribed p) {E : Finset (Sym2 (Lattice d))}
    (hfin : (tree ω a).Finite) {x : Lattice d} (hx : x ∈ prescribedSites p) :
    (tree (exteriorConfiguration E ω) x).Finite := by
  apply Set.Finite.subset hfin
  rw [← treeEq_of_support_mem hocc hx]
  exact tree_mono_of_graph_le (exterior_le E ω) x

private theorem exterior_full_event_single (p : G.Path a b) {ω : Configuration d} (hω : ω.IsAcyclic) :
    ω ∈ (exteriorConfiguration (prescribedEdges p) ⁻¹' separatedFinite (prescribedSites p)) ∩
      interiorConfigurationEvent (prescribedEdges p) (prescribedEdges p) ↔
    ω ∈ containsPrescribed p ∩ sameFinite a b := by
  constructor
  · rintro ⟨hSep, hFull⟩
    have hp := (containsPrescribed_iff_full p ω).mpr hFull
    have ht := tree_subset_componentUnion_of_insertion
      (start_mem_prescribedSites p) Finset.Subset.rfl hSep
      (fun x y h => (prescribedEnds p x y h).1)
      (fun x y h _ => (prescribedEnds p x y h).2)
    exact ⟨hp, (treeEq_of_support_mem hp (end_mem_prescribedSites p)).symm,
      (componentUnion_finite Finset.Subset.rfl hSep).subset ht⟩
  · rintro ⟨hp, hfin⟩
    refine ⟨?_, (containsPrescribed_iff_full p ω).mp hp⟩
    exact ⟨fun x hx => finite_of_contained p hp hfin.2 hx,
      prescribedVertices_separated_after_deletion hω hp Finset.Subset.rfl⟩

theorem IsWiredGibbs.prescribedPathProbability {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (hEdges : ∀ ⦃x y⦄, G.Adj x y → nearestNeighbour x y)
    (p : G.Path a b) :
    μ.real (containsPrescribed p ∩ sameFinite a b) =
      β ^ p.1.length * δ μ (prescribedSites p) := by
  letI : IsProbabilityMeasure μ := hG.2.1
  let E := prescribedEdges p
  let S := prescribedSites p
  let A := exteriorConfiguration E ⁻¹' separatedFinite S
  have hOdds := hG.local_odds (B := E) (B' := ∅) (A := A)
    (prescribedEdges_lattice p hEdges) (Finset.Subset.refl E) (Finset.empty_subset E)
    (measurableSet_exterior_separated E S)
    (fun ω hω => ⟨admissible_prescribed_path p ω hω, wiredAdmissible_empty E ω⟩)
    (k := p.1.length) (by simp [E, card_prescribedEdges])
  have hu : μ.real (A ∩ interiorConfigurationEvent E E) =
      μ.real (containsPrescribed p ∩ sameFinite a b) := by
    apply measureReal_congr
    filter_upwards [hG.2.2.1] with ω hω
    exact propext (exterior_full_event_single p hω.1)
  have hl : A ∩ interiorConfigurationEvent E ∅ = separatedFinite S :=
    exterior_empty_event_eq (prescribedEnds p)
  have h := congrArg ENNReal.toReal hOdds
  change μ.real (A ∩ interiorConfigurationEvent E E) =
    (ENNReal.ofReal (β ^ p.1.length) * μ (A ∩ interiorConfigurationEvent E ∅)).toReal at h
  rw [hu, hl, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hG.1.le _)] at h
  exact h

private theorem prescribedEdges_disjoint {u v : Lattice d} (p : G.Path a b) (q : G.Path u v)
    (hd : Disjoint (prescribedSites p) (prescribedSites q)) :
    Disjoint (prescribedEdges p) (prescribedEdges q) := by
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro hp hq
    exact Finset.disjoint_left.mp hd
      (prescribedEdge_fst_mem_sites hp) (prescribedEdge_fst_mem_sites hq)

private theorem exterior_full_event_pair {u v : Lattice d} (p : G.Path a u) (q : G.Path b v)
    (hd : Disjoint (prescribedSites p) (prescribedSites q)) {ω : Configuration d} (hω : ω.IsAcyclic) :
    ω ∈ (exteriorConfiguration (prescribedEdges p ∪ prescribedEdges q) ⁻¹'
        separatedFinite (prescribedSites p ∪ prescribedSites q)) ∩
      interiorConfigurationEvent (prescribedEdges p ∪ prescribedEdges q)
        (prescribedEdges p ∪ prescribedEdges q) ↔
    ω ∈ (containsPrescribed p ∩ containsPrescribed q) ∩ twoFinite a u v b := by
  let E := prescribedEdges p ∪ prescribedEdges q
  let U := prescribedSites p
  let W := prescribedSites q
  have hEnds : ∀ x y, s(x,y) ∈ E → x ∈ U ∪ W ∧ y ∈ U ∪ W := by
    intro x y he
    rcases Finset.mem_union.mp he with hp | hq
    · exact ⟨Finset.mem_union_left W (prescribedEdge_fst_mem_sites hp),
        Finset.mem_union_left W (prescribedEdge_snd_mem_sites hp)⟩
    · exact ⟨Finset.mem_union_right U (prescribedEdge_fst_mem_sites hq),
        Finset.mem_union_right U (prescribedEdge_snd_mem_sites hq)⟩
  constructor
  · rintro ⟨hSep, hFull⟩
    have hFull' := interior_full_iff.mp hFull
    have hp : ω ∈ containsPrescribed p := fun e he =>
      hFull' (Finset.mem_union_left _ (List.mem_toFinset.mpr he))
    have hq : ω ∈ containsPrescribed q := fun e he =>
      hFull' (Finset.mem_union_right _ (List.mem_toFinset.mpr he))
    have hSubU : tree ω a ⊆ componentUnion (exteriorConfiguration E ω) U := by
      refine tree_subset_componentUnion_of_insertion (start_mem_prescribedSites p) Finset.subset_union_left
        hSep (fun x y h => (hEnds x y h).1) ?_
      intro x y he hx
      rcases Finset.mem_union.mp he with hp | hq
      · exact prescribedEdge_snd_mem_sites hp
      · exact ((Finset.disjoint_left.mp hd) hx (prescribedEdge_fst_mem_sites hq)).elim
    have hSubW : tree ω b ⊆ componentUnion (exteriorConfiguration E ω) W := by
      refine tree_subset_componentUnion_of_insertion (start_mem_prescribedSites q) Finset.subset_union_right
        hSep (fun x y h => (hEnds x y h).1) ?_
      intro x y he hx
      rcases Finset.mem_union.mp he with hp | hq
      · exact ((Finset.disjoint_left.mp hd) (prescribedEdge_fst_mem_sites hp) hx).elim
      · exact prescribedEdge_snd_mem_sites hq
    have hDisj := componentUnion_disjoint hd hSep
    have hdTrees : tree ω a ≠ tree ω b := by
      intro h
      have ha : a ∈ tree ω a := rfl
      exact (Set.disjoint_left.mp hDisj) (hSubU ha) (hSubW (h ▸ ha))
    have hFiniteU := (componentUnion_finite (S := U) (T := U ∪ W) Finset.subset_union_left hSep).subset hSubU
    have hFiniteW := (componentUnion_finite (S := W) (T := U ∪ W) Finset.subset_union_right hSep).subset hSubW
    have hvb := treeEq_of_support_mem hq (end_mem_prescribedSites q)
    exact ⟨⟨hp, hq⟩, ⟨⟨(treeEq_of_support_mem hp (end_mem_prescribedSites p)).symm, hFiniteU⟩,
      ⟨hvb, hvb.symm ▸ hFiniteW⟩⟩, hdTrees⟩
  · rintro ⟨⟨hp, hq⟩, ⟨hfin, hfin'⟩, hne⟩
    refine ⟨?_, interior_full_iff.mpr ?_⟩
    · change exteriorConfiguration E ω ∈ separatedFinite (U ∪ W)
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hU | hW
        · exact finite_of_contained p hp hfin.2 hU
        · exact finite_of_contained q hq (hfin'.1 ▸ hfin'.2) hW
      · intro x hx y hy hEq
        have hOrig : tree ω x = tree ω y := (tree_eq_iff_reachable _ _ _).mpr
          (((tree_eq_iff_reachable _ _ _).mp hEq).mono (exterior_le E ω))
        rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
        · exact prescribedVertices_separated_after_deletion hω hp Finset.subset_union_left hx hy hEq
        · exact (hne ((treeEq_of_support_mem hp hx).symm.trans (hOrig.trans
            (treeEq_of_support_mem hq hy)))).elim
        · exact (hne ((treeEq_of_support_mem hp hy).symm.trans (hOrig.symm.trans
            (treeEq_of_support_mem hq hx)))).elim
        · exact prescribedVertices_separated_after_deletion hω hq Finset.subset_union_right hx hy hEq
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hp (List.mem_toFinset.mp he)
      · exact hq (List.mem_toFinset.mp he)

theorem IsWiredGibbs.prescribedPairProbability {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (hEdges : ∀ ⦃x y⦄, G.Adj x y → nearestNeighbour x y)
    {u v : Lattice d} (p : G.Path a u) (q : G.Path b v)
    (hd : Disjoint (prescribedSites p) (prescribedSites q)) :
    μ.real ((containsPrescribed p ∩ containsPrescribed q) ∩ twoFinite a u v b) =
      (β ^ p.1.length * β ^ q.1.length) * δ μ (prescribedSites p ∪ prescribedSites q) := by
  letI : IsProbabilityMeasure μ := hG.2.1
  let E := prescribedEdges p ∪ prescribedEdges q
  let S := prescribedSites p ∪ prescribedSites q
  let A := exteriorConfiguration E ⁻¹' separatedFinite S
  have hEnds : ∀ x y, s(x,y) ∈ E → x ∈ S ∧ y ∈ S := by
    intro x y he
    rcases Finset.mem_union.mp he with hp | hq
    · exact ⟨Finset.mem_union_left _ (prescribedEdge_fst_mem_sites hp),
        Finset.mem_union_left _ (prescribedEdge_snd_mem_sites hp)⟩
    · exact ⟨Finset.mem_union_right _ (prescribedEdge_fst_mem_sites hq),
        Finset.mem_union_right _ (prescribedEdge_snd_mem_sites hq)⟩
  have hE : ∀ e ∈ E, IsLatticeEdge e := fun e he =>
    (Finset.mem_union.mp he).elim (prescribedEdges_lattice p hEdges e)
      (prescribedEdges_lattice q hEdges e)
  have hOdds := hG.local_odds (B := E) (B' := ∅) (A := A)
    hE (Finset.Subset.refl E) (Finset.empty_subset E)
    (measurableSet_exterior_separated E S)
    (fun ω hω => ⟨admissible_disjoint_paths p q hd ω hω, wiredAdmissible_empty E ω⟩)
    (k := p.1.length + q.1.length)
    (by dsimp [E]; rw [Finset.card_union_of_disjoint
             (prescribedEdges_disjoint p q hd), card_prescribedEdges, card_prescribedEdges]; simp)
  have hu : μ.real (A ∩ interiorConfigurationEvent E E) =
      μ.real ((containsPrescribed p ∩ containsPrescribed q) ∩ twoFinite a u v b) := by
    apply measureReal_congr
    filter_upwards [hG.2.2.1] with ω hω
    exact propext (exterior_full_event_pair p q hd hω.1)
  have hl : A ∩ interiorConfigurationEvent E ∅ = separatedFinite S :=
    exterior_empty_event_eq hEnds
  have h := congrArg ENNReal.toReal hOdds
  change μ.real (A ∩ interiorConfigurationEvent E E) =
    (ENNReal.ofReal (β ^ (p.1.length + q.1.length)) * μ (A ∩ interiorConfigurationEvent E ∅)).toReal at h
  rw [hu, hl, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hG.1.le _), pow_add] at h
  exact h


private theorem countable_prescribedPaths : Countable (G.Path a b) :=
  Function.Injective.countable (f := fun p : G.Path a b => p.1.edges)
    (fun _ _ h => Subtype.ext (SimpleGraph.Walk.edges_injective h))

private theorem prescribedPaths_eq_of_contained {p q : G.Path a b} {ω : Configuration d}
    (hω : ω.IsAcyclic) (hp : ω ∈ containsPrescribed p) (hq : ω ∈ containsPrescribed q) :
    p = q := by
  let p' : ω.Path a b := ⟨p.1.transfer ω hp, by simp [SimpleGraph.Walk.isPath_def, p.2.support_nodup]⟩
  let q' : ω.Path a b := ⟨q.1.transfer ω hq, by simp [SimpleGraph.Walk.isPath_def, q.2.support_nodup]⟩
  have hEq := congrArg (fun w : ω.Path a b => w.1.edges) (hω.path_unique p' q')
  exact Subtype.ext (SimpleGraph.Walk.edges_injective (by simpa [p', q'] using hEq))

private theorem exists_contained_of_reachable {ω : Configuration d}
    (hG : @LE.le (SimpleGraph (Lattice d)) _ ω G)
    (h : ω.Reachable a b) : ∃ p : G.Path a b, ω ∈ containsPrescribed p := by
  obtain ⟨w⟩ := h
  let p : ω.Path a b := w.toPath
  let p' : G.Path a b :=
    ⟨p.1.mapLe hG, (SimpleGraph.Walk.mapLe_isPath hG).mpr p.2⟩
  refine ⟨p', fun e he => p.1.edges_subset_edgeSet ?_⟩
  simp only [p', SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_map, List.mem_map] at he
  obtain ⟨z, hz, rfl⟩ := he
  have hzMap : Sym2.map (SimpleGraph.Hom.ofLE hG) z = z := by
    induction z using Sym2.ind
    rfl
  rwa [hzMap]

theorem IsWiredGibbs.finiteTwoPoint_pathSum {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (hEdges : ∀ ⦃x y⦄, G.Adj x y → nearestNeighbour x y)
    (hCover : ∀ ⦃ω : Configuration d⦄, IsLatticeForest ω → @LE.le (SimpleGraph (Lattice d)) _ ω G) :
    finiteTwoPoint μ a b =
      pathSum (fun p : G.Path a b => β ^ p.1.length * δ μ (prescribedSites p)) := by
  letI : IsProbabilityMeasure μ := hG.2.1
  letI : Countable (G.Path a b) := countable_prescribedPaths
  let events (p : G.Path a b) := containsPrescribed p ∩ sameFinite a b
  have hUnion : (⋃ p, events p) =ᵐ[μ] sameFinite a b := by
    filter_upwards [hG.2.2.1] with ω hω
    apply propext
    constructor
    · intro h
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h
      exact hp.2
    · intro hfin
      obtain ⟨p, hp⟩ := exists_contained_of_reachable (hCover hω)
        ((tree_eq_iff_reachable _ _ _).mp hfin.1)
      exact Set.mem_iUnion.mpr ⟨p, hp, hfin⟩
  have hDis : Pairwise (Function.onFun (AEDisjoint μ) events) := by
    intro p q hne
    apply measure_zero_iff_ae_nmem.mpr
    filter_upwards [hG.2.2.1] with ω hω
    rintro ⟨hp, hq⟩
    exact hne (prescribedPaths_eq_of_contained hω.1 hp.1 hq.1)
  calc
    finiteTwoPoint μ a b = μ.real (⋃ p, events p) :=
      measureReal_congr hUnion.symm
    _ = pathSum (fun p => μ.real (events p)) :=
      measureReal_iUnion_eq_pathSum μ events (fun p =>
        (measurableSet_containsPrescribed p).inter (measurableSet_sameFinite _ _)) hDis
    _ = _ := by
      congr 1
      funext p
      exact hG.prescribedPathProbability hEdges p

private theorem prescribedSites_disjoint_of_twoFinite {u v : Lattice d}
    {p : G.Path a u} {q : G.Path b v} {ω : Configuration d}
    (hp : ω ∈ containsPrescribed p) (hq : ω ∈ containsPrescribed q)
    (hfin : ω ∈ twoFinite a u v b) :
    Disjoint (prescribedSites p) (prescribedSites q) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hfin.2 ((treeEq_of_support_mem hp hx).symm.trans (treeEq_of_support_mem hq hy))

theorem IsWiredGibbs.twoFinite_pathSum {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (hEdges : ∀ ⦃x y⦄, G.Adj x y → nearestNeighbour x y)
    (hCover : ∀ ⦃ω : Configuration d⦄, IsLatticeForest ω → @LE.le (SimpleGraph (Lattice d)) _ ω G)
    {u v : Lattice d} :
    μ.real (twoFinite a u v b) =
      pathSum (fun pq : G.Path a u × G.Path b v =>
        if Disjoint (prescribedSites pq.1) (prescribedSites pq.2) then
          (β ^ pq.1.1.length * β ^ pq.2.1.length) *
            δ μ (prescribedSites pq.1 ∪ prescribedSites pq.2) else 0) := by
  letI : IsProbabilityMeasure μ := hG.2.1
  letI : Countable (G.Path a u) := countable_prescribedPaths
  letI : Countable (G.Path b v) := countable_prescribedPaths
  let events (pq : G.Path a u × G.Path b v) :=
    (containsPrescribed pq.1 ∩ containsPrescribed pq.2) ∩ twoFinite a u v b
  have hUnion : (⋃ p, events p) =ᵐ[μ] twoFinite a u v b := by
    filter_upwards [hG.2.2.1] with ω hω
    apply propext
    constructor
    · intro h
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h
      exact hp.2
    · intro hfin
      have hFirst : ω ∈ sameFinite a u := hfin.1.1
      have hSecond : ω ∈ sameFinite v b := hfin.1.2
      obtain ⟨p, hp⟩ := exists_contained_of_reachable (hCover hω)
        ((tree_eq_iff_reachable _ _ _).mp hFirst.1)
      obtain ⟨q, hq⟩ := exists_contained_of_reachable (hCover hω)
        ((tree_eq_iff_reachable _ _ _).mp hSecond.1.symm)
      exact Set.mem_iUnion.mpr ⟨(p,q), ⟨hp,hq⟩, hfin⟩
  have hDis : Pairwise (Function.onFun (AEDisjoint μ) events) := by
    intro p q hne
    apply measure_zero_iff_ae_nmem.mpr
    filter_upwards [hG.2.2.1] with ω hω
    rintro ⟨hp, hq⟩
    exact hne (Prod.ext (prescribedPaths_eq_of_contained hω.1 hp.1.1 hq.1.1)
      (prescribedPaths_eq_of_contained hω.1 hp.1.2 hq.1.2))
  calc
    μ.real (twoFinite a u v b) = μ.real (⋃ p, events p) :=
      measureReal_congr hUnion.symm
    _ = pathSum (fun p => μ.real (events p)) :=
      measureReal_iUnion_eq_pathSum μ events (fun p =>
        ((measurableSet_containsPrescribed p.1).inter (measurableSet_containsPrescribed p.2)).inter
          (measurableSet_twoFinite _ _ _ _)) hDis
    _ = _ := by
      congr 1
      funext pq
      split_ifs with h
      · exact hG.prescribedPairProbability hEdges pq.1 pq.2 h
      · have hEmpty : events pq = ∅ := Set.eq_empty_iff_forall_not_mem.mpr
          (fun ω hω => h (prescribedSites_disjoint_of_twoFinite hω.1.1 hω.1.2 hω.2))
        simp [hEmpty]

/-- The single-path expansion for the physical lattice. -/
theorem IsWiredGibbs.finiteTwoPoint_latticePaths {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (a b : Lattice d) :
    finiteTwoPoint μ a b =
      pathSum (fun p : LatticePath d a b => pathWeight β p * δ μ (pathSites p)) :=
  hG.finiteTwoPoint_pathSum (G := latticeGraph d) (fun _ _ h => h) (fun _ hω => hω.2)

/-- The two-tree expansion over disjoint paths on the physical lattice. -/
theorem IsWiredGibbs.twoFinite_latticePaths {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (a u v b : Lattice d) :
    μ.real (twoFinite a u v b) =
      pathSum (fun pq : LatticePath d a u × LatticePath d b v =>
        if Disjoint (pathSites pq.1) (pathSites pq.2) then
          (pathWeight β pq.1 * pathWeight β pq.2) * δ μ (pathSites pq.1 ∪ pathSites pq.2)
        else 0) :=
  hG.twoFinite_pathSum (G := latticeGraph d) (fun _ _ h => h) (fun _ hω => hω.2)

end ArborealGas
