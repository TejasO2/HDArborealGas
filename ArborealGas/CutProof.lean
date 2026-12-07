import ArborealGas.EventLemmas
import ArborealGas.CutGraph
import ArborealGas.GibbsSpecification

/-! # Single-edge resampling of forest paths -/

namespace ArborealGas

open Classical MeasureTheory SimpleGraph
open scoped BigOperators ENNReal Sym2

private theorem exterior_singleton {d : ℕ} (ω : Configuration d) (u v : Lattice d) :
    exteriorConfiguration {s(u,v)} ω = ω.deleteEdges {s(u,v)} := by
  simp [exteriorConfiguration]

private theorem exterior_singleton_eq_self {d : ℕ} {ω : Configuration d}
    {u v : Lattice d} (h : ¬ω.Adj u v) :
    exteriorConfiguration {s(u,v)} ω = ω := by
  rw [exterior_singleton, deleteEdges_eq_self]
  simpa [Set.disjoint_singleton_right, mem_edgeSet] using h

private theorem tree_mono {d : ℕ} {G H : Configuration d} (h : @LE.le (SimpleGraph (Lattice d)) _ G H) (a : Lattice d) :
    tree G a ⊆ tree H a := by
  intro x hx
  change G.connectedComponentMk x = G.connectedComponentMk a at hx
  change H.connectedComponentMk x = H.connectedComponentMk a
  rw [ConnectedComponent.eq] at hx ⊢
  exact hx.mono h

private theorem mem_tree_iff {d : ℕ} (G : Configuration d) (x u : Lattice d) :
    x ∈ tree G u ↔ G.Reachable u x := by
  change G.connectedComponentMk x = G.connectedComponentMk u ↔ _
  rw [ConnectedComponent.eq, reachable_comm]

private theorem dart_edge_eq {V : Type*} {G : SimpleGraph V} (e : G.Dart) {u v : V}
    (hu : e.fst = u) (hv : e.snd = v) : e.edge = s(u,v) :=
  congrArg Sym2.mk (Prod.ext hu hv)

private theorem tree_delete_union {d : ℕ} {G : Configuration d} (hG : G.IsAcyclic)
    {u v : Lattice d} (huv : G.Adj u v) :
    tree G u = tree (G.deleteEdges {s(u,v)}) u ∪ tree (G.deleteEdges {s(u,v)}) v := by
  ext z
  simp only [Set.mem_union, mem_tree_iff]
  constructor
  · intro h
    obtain ⟨p, hp, _⟩ := h.exists_path_of_dist
    by_cases he : s(u,v) ∈ p.edges
    · obtain ⟨e, hm, hs | hs⟩ := dart_of_edge_mem p he
      · exact Or.inr (by simpa [dart_edge_eq e hs.1 hs.2, hs.1, hs.2] using
          (delete_reachable_sides p hp.isTrail e hm).2)
      · exact False.elim (delete_not_reachable hG huv (by
          simpa [dart_edge_eq e hs.1 hs.2, hs.1, hs.2, Sym2.eq_swap] using
            (delete_reachable_sides p hp.isTrail e hm).1))
    · exact Or.inl (delete_reachable_of_not_mem p he)
  · rintro (h | h)
    · exact h.mono (G.deleteEdges_le _)
    · exact huv.reachable.trans (h.mono (G.deleteEdges_le _))


private theorem wiredAdmissible_singleton {d : ℕ} (ω : Configuration d) (u v : Lattice d)
    (h : wiredExteriorClass {s(u,v)} ω u ≠ wiredExteriorClass {s(u,v)} ω v) :
    wiredAdmissible {s(u,v)} {s(u,v)} ω := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [wiredEdgeImage, Sym2.mk_isDiag_iff]
  · simp
  · simpa [wiredEdgeImage] using
      acyclic_singleton_graph (wiredExteriorClass {s(u,v)} ω u)
        (wiredExteriorClass {s(u,v)} ω v)

private theorem interior_singleton_full {d : ℕ} (u v : Lattice d) :
    interiorConfigurationEvent {s(u,v)} {s(u,v)} = {ω : Configuration d | ω.Adj u v} := by
  ext ω
  simp only [interiorConfigurationEvent, Set.mem_setOf_eq, Finset.coe_singleton]
  rw [Set.inter_eq_right, Set.singleton_subset_iff, mem_edgeSet]

private theorem interior_singleton_empty {d : ℕ} (u v : Lattice d) :
    interiorConfigurationEvent {s(u,v)} ∅ = {ω : Configuration d | ¬ω.Adj u v} := by
  ext ω
  simp [interiorConfigurationEvent, Set.inter_singleton_eq_empty, mem_edgeSet]

private theorem local_odds_singleton {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) {u v : Lattice d} (huv : nearestNeighbour u v)
    {A : Set (Configuration d)} (hA : MeasurableSet A)
    (hclass : ∀ ω ∈ exteriorConfiguration {s(u,v)} ⁻¹' A,
      wiredExteriorClass {s(u,v)} ω u ≠ wiredExteriorClass {s(u,v)} ω v) :
    μ ((exteriorConfiguration {s(u,v)} ⁻¹' A) ∩ {ω | ω.Adj u v}) =
      ENNReal.ofReal β * μ ((exteriorConfiguration {s(u,v)} ⁻¹' A) ∩ {ω | ¬ω.Adj u v}) := by
  rw [← interior_singleton_full, ← interior_singleton_empty]
  have h := hG.local_odds (E := {s(u,v)}) (B := {s(u,v)}) (B' := ∅)
    (A := exteriorConfiguration {s(u,v)} ⁻¹' A)
    (fun e he => ⟨u, v, Finset.mem_singleton.mp he, huv⟩)
    (Finset.Subset.refl _) (Finset.empty_subset _)
    (measurable_exteriorConfiguration _ hA)
    (fun ω hω => ⟨wiredAdmissible_singleton ω u v (hclass ω hω),
      wiredAdmissible_empty _ _⟩) (k := 1) (by simp)
  simpa using h

/-- The exterior of an oriented occupied path edge consists, at the two
specified locations, of the two separated finite trees. -/
private def openSecondCut {d : ℕ} (a b u v : Lattice d) : Set (Configuration d) :=
  (exteriorConfiguration {s(u,v)} ⁻¹' twoFinite a u v b) ∩ {ω | ω.Adj u v}

private theorem measurableSet_openSecondCut {d : ℕ} (a b u v : Lattice d) :
    MeasurableSet (openSecondCut a b u v) :=
  (exteriorMeasurableSpace_le _ _ (measurable_exteriorConfiguration _
    (measurableSet_twoFinite a u v b))).inter (measurableSet_edge u v)

private theorem ext_twoFinite_closed {d : ℕ} (a b u v : Lattice d) :
    (exteriorConfiguration {s(u,v)} ⁻¹' twoFinite a u v b) ∩ {ω | ¬ ω.Adj u v} =
      twoFinite a u v b := by
  ext ω
  constructor
  · rintro ⟨h, hc⟩
    change exteriorConfiguration {s(u,v)} ω ∈ twoFinite a u v b at h
    rwa [exterior_singleton_eq_self hc] at h
  · intro h
    obtain ⟨⟨hau,hvb⟩,hab⟩ := h
    have hnot : ¬ ω.Adj u v := by
      intro huv
      exact hab (hau.1.trans (((tree_eq_iff_reachable ω u v).mpr huv.reachable).trans hvb.1))
    refine ⟨?_, hnot⟩
    change exteriorConfiguration {s(u,v)} ω ∈ twoFinite a u v b
    rw [exterior_singleton_eq_self hnot]
    exact ⟨⟨hau,hvb⟩,hab⟩

private theorem measure_openSecondCut {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (a b u v : Lattice d) (huv : nearestNeighbour u v) :
    μ (openSecondCut a b u v) = ENNReal.ofReal β * μ (twoFinite a u v b) := by
  unfold openSecondCut
  suffices h : μ ((exteriorConfiguration {s(u,v)} ⁻¹' twoFinite a u v b) ∩
      {ω | ω.Adj u v}) = ENNReal.ofReal β * μ
      ((exteriorConfiguration {s(u,v)} ⁻¹' twoFinite a u v b) ∩ {ω | ¬ ω.Adj u v}) by
    rwa [ext_twoFinite_closed] at h
  apply local_odds_singleton hG huv (measurableSet_twoFinite a u v b)
  intro ω h
  obtain ⟨⟨hau,hvb⟩,hab⟩ := h
  simp only [ne_eq, wiredExteriorClass_eq_iff]
  rintro (heq | hi)
  · exact hab (hau.1.trans (heq.trans hvb.1))
  · exact (hi.2 hvb.2)


private theorem openSecondCut_sameFinite {d : ℕ} {ω : Configuration d}
    (hω : ω.IsAcyclic) {a b u v : Lattice d} (h : ω ∈ openSecondCut a b u v) :
    ω ∈ sameFinite a b := by
  obtain ⟨he, huv⟩ := h
  change exteriorConfiguration {s(u,v)} ω ∈ twoFinite a u v b at he
  change ω.Adj u v at huv
  rw [exterior_singleton] at he
  obtain ⟨⟨hau,hvb⟩,_⟩ := he
  let H := ω.deleteEdges {s(u,v)}
  have ha := (tree_eq_iff_reachable H a u).mp hau.1
  have hb := (tree_eq_iff_reachable H v b).mp hvb.1
  have ha' := ha.mono (ω.deleteEdges_le {s(u,v)})
  have hb' := hb.mono (ω.deleteEdges_le {s(u,v)})
  refine ⟨(tree_eq_iff_reachable ω a b).mpr (ha'.trans (huv.reachable.trans hb')), ?_⟩
  rw [(tree_eq_iff_reachable ω a u).mpr ha', tree_delete_union hω huv, ← hau.1]
  exact hau.2.union hvb.2

private theorem openSecondCut_iff_dart {d : ℕ} {ω : Configuration d}
    (hω : ω.IsAcyclic) {a b u v : Lattice d} (hab : ω ∈ sameFinite a b)
    (p : ω.Path a b) :
    ω ∈ openSecondCut a b u v ↔ ∃ e ∈ p.1.darts, e.fst = u ∧ e.snd = v := by
  let H := ω.deleteEdges {s(u,v)}
  constructor
  · rintro ⟨he, huv⟩
    change exteriorConfiguration {s(u,v)} ω ∈ twoFinite a u v b at he
    change ω.Adj u v at huv
    rw [exterior_singleton] at he
    obtain ⟨⟨hau, hvb⟩, hn⟩ := he
    have ha := (tree_eq_iff_reachable H a u).mp hau.1
    have hedge : s(u,v) ∈ p.1.edges := by
      by_contra h
      exact hn ((tree_eq_iff_reachable H a b).mpr (delete_reachable_of_not_mem p.1 h))
    obtain ⟨e, hm, hs | hs⟩ := dart_of_edge_mem p.1 hedge
    · exact ⟨e, hm, hs⟩
    · have hrev : H.Reachable a v := by
        simpa [dart_edge_eq e hs.1 hs.2, hs.1, hs.2, Sym2.eq_swap] using
          (delete_reachable_sides p.1 p.2.isTrail e hm).1
      exact False.elim (delete_not_reachable hω huv (ha.symm.trans hrev))
  · rintro ⟨e, hm, hs₁, hs₂⟩
    have huv : ω.Adj u v := by simpa [hs₁, hs₂] using e.adj
    have ⟨ha, hb⟩ := delete_reachable_sides p.1 p.2.isTrail e hm
    simp only [dart_edge_eq e hs₁ hs₂, hs₁, hs₂] at ha hb
    refine ⟨?_,huv⟩
    change exteriorConfiguration {s(u,v)} ω ∈ twoFinite a u v b
    rw [exterior_singleton]
    have hEq1 := (tree_eq_iff_reachable H a u).mpr ha
    have hEq2 := (tree_eq_iff_reachable H v b).mpr hb
    have hA : (tree H a).Finite := hab.2.subset (tree_mono (ω.deleteEdges_le _) a)
    have hV : (tree H v).Finite := by
      rw [hEq2]
      have hbfin : (tree ω b).Finite := hab.1 ▸ hab.2
      exact hbfin.subset (tree_mono (ω.deleteEdges_le _) b)
    refine ⟨⟨⟨hEq1,hA⟩,⟨hEq2,hV⟩⟩,?_⟩
    intro he
    exact delete_not_reachable hω huv
      ((tree_eq_iff_reachable H u v).mp (hEq1.symm.trans (he.trans hEq2.symm)))

private noncomputable def dartIndex {d : ℕ} {ω : Configuration d} (hω : IsLatticeForest ω)
    (e : ω.Dart) : Lattice d × (Fin d × Bool) :=
  ⟨e.fst, Classical.choose ((coordinate_neighbour_iff_directedStep e.fst e.snd).mp (hω.2 e.adj))⟩

private theorem dartIndex_end {d : ℕ} {ω : Configuration d} (hω : IsLatticeForest ω)
    (e : ω.Dart) :
    (dartIndex hω e).1 + directedStep (dartIndex hω e).2 = e.snd :=
  (Classical.choose_spec ((coordinate_neighbour_iff_directedStep e.fst e.snd).mp
    (hω.2 e.adj))).symm

private theorem dartIndex_injective {d : ℕ} {ω : Configuration d} (hω : IsLatticeForest ω) :
    Function.Injective (dartIndex hω) := by
  intro e f h
  apply Dart.ext
  have hF : (dartIndex hω e).1 = (dartIndex hω f).1 := congrArg Prod.fst h
  exact Prod.ext hF
    (by simpa only [dartIndex_end] using congrArg (fun x : Lattice d × (Fin d × Bool) =>
      x.1 + directedStep x.2) h)

private theorem mem_dartIndex_iff {d : ℕ} {ω : Configuration d} (hω : IsLatticeForest ω)
    {a b : Lattice d} (hab : ω ∈ sameFinite a b) (p : ω.Path a b)
    (k : Lattice d × (Fin d × Bool)) :
    ω ∈ openSecondCut a b k.1 (k.1 + directedStep k.2) ↔
      k ∈ p.1.darts.toFinset.image (dartIndex hω) := by
  rw [openSecondCut_iff_dart hω.1 hab p, Finset.mem_image]
  constructor
  · rintro ⟨e, he, h₁, h₂⟩
    refine ⟨e, List.mem_toFinset.mpr he, Prod.ext h₁ ?_⟩
    apply directedStep_injective
    have he' : e.fst + directedStep (dartIndex hω e).2 = e.snd := dartIndex_end hω e
    rw [h₁, h₂] at he'
    exact add_left_cancel he'
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, List.mem_toFinset.mp he, rfl, (dartIndex_end hω e).symm⟩


private theorem openSecondCut_count {d : ℕ} {ω : Configuration d}
    (hω : IsLatticeForest ω) (a b : Lattice d) :
    ((sameFinite a b).indicator (fun _ => (1 : ℝ≥0∞)) ω) +
      (∑' k : Lattice d × (Fin d × Bool),
        (openSecondCut a b k.1 (k.1 + directedStep k.2)).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
      (finitePathVertexCount a b ω : ℝ≥0∞) := by
  by_cases hab : ω ∈ sameFinite a b
  · have hr : ω.Reachable a b := (tree_eq_iff_reachable ω a b).mp hab.1
    obtain ⟨p, hp, _⟩ := hr.exists_path_of_dist
    let path : ω.Path a b := ⟨p,hp⟩
    let K := p.darts.toFinset.image (dartIndex hω)
    have hK (k : Lattice d × (Fin d × Bool)) :
        ω ∈ openSecondCut a b k.1 (k.1 + directedStep k.2) ↔ k ∈ K :=
      mem_dartIndex_iff hω hab path k
    rw [tsum_eq_sum (s := K) (fun k hk => Set.indicator_of_not_mem ((hK k).not.mpr hk) _)]
    have hconst (k : Lattice d × (Fin d × Bool)) (hk : k ∈ K) :
        (openSecondCut a b k.1 (k.1 + directedStep k.2)).indicator
          (fun _ => (1 : ℝ≥0∞)) ω = 1 := Set.indicator_of_mem ((hK k).mpr hk) _
    rw [Finset.sum_congr rfl hconst]
    have hcard : K.card = p.length := by
      unfold K
      rw [Finset.card_image_of_injective _ (dartIndex_injective hω),
        List.toFinset_card_of_nodup (Walk.darts_nodup_of_support_nodup hp.support_nodup), Walk.length_darts]
    rw [Set.indicator_of_mem hab, finitePathVertexCount_eq_support_length hω.1 hab path]
    simp [hcard, path, add_comm]
  · have hh (k : Lattice d × (Fin d × Bool)) :
        (openSecondCut a b k.1 (k.1 + directedStep k.2)).indicator
          (fun _ => (1 : ℝ≥0∞)) ω = 0 :=
      Set.indicator_of_not_mem (fun hm => hab (openSecondCut_sameFinite hω.1 hm)) _
    simp [hh, finitePathVertexCount, hab]

private theorem tsum_mul_sum_of_fintype {X Y : Type*} [Fintype Y]
    (c : ℝ≥0∞) (f : X × Y → ℝ≥0∞) :
    (∑' k : X × Y, c * f k) = c * ∑' x : X, ∑ y : Y, f (x,y) := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
  simp only [tsum_fintype]

/-- Deleting each occupied edge of the finite path yields the two-component event
in the stated orientation. The first term accounts for the extra vertex. -/
theorem IsWiredGibbs.secondCutIdentity {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (a b : Lattice d) :
    finitePathVertexMass μ a b = μ (sameFinite a b) + ENNReal.ofReal β *
      ∑' u, ∑ i : Fin d × Bool, μ (twoFinite a u (u + directedStep i) b) := by
  let A (k : Lattice d × (Fin d × Bool)) := openSecondCut a b k.1 (k.1 + directedStep k.2)
  let F (k : Lattice d × (Fin d × Bool)) := (A k).indicator (fun _ => (1 : ℝ≥0∞))
  let D := (sameFinite a b).indicator (fun _ => (1 : ℝ≥0∞))
  have hA (k : Lattice d × (Fin d × Bool)) : MeasurableSet (A k) :=
    measurableSet_openSecondCut a b _ _
  have hF (k : Lattice d × (Fin d × Bool)) : Measurable (F k) :=
    measurable_const.indicator (hA k)
  have hD : Measurable D := measurable_const.indicator (measurableSet_sameFinite a b)
  have odds (k : Lattice d × (Fin d × Bool)) :
      μ (A k) = ENNReal.ofReal β * μ (twoFinite a k.1 (k.1 + directedStep k.2) b) :=
    measure_openSecondCut hG a b k.1 (k.1 + directedStep k.2)
      ((coordinate_neighbour_iff_directedStep _ _).mpr ⟨k.2,rfl⟩)
  calc
    finitePathVertexMass μ a b = ∫⁻ ω, D ω + ∑' k, F k ω ∂μ :=
      lintegral_congr_ae (hG.2.2.1.mono (fun ω hω => (openSecondCut_count hω a b).symm))
    _ = (∫⁻ ω, D ω ∂μ) + ∫⁻ ω, ∑' k, F k ω ∂μ :=
      lintegral_add_left hD _
    _ = μ (sameFinite a b) + ∑' k, μ (A k) := by
      apply congrArg₂ (· + ·)
      · exact lintegral_indicator_one (measurableSet_sameFinite a b)
      · rw [lintegral_tsum (fun k => (hF k).aemeasurable)]
        exact tsum_congr (fun k => lintegral_indicator_one (hA k))
    _ = _ := by
      congr 1
      calc
        (∑' k, μ (A k)) = ∑' k, ENNReal.ofReal β * μ
          (twoFinite a k.1 (k.1 + directedStep k.2) b) := tsum_congr odds
        _ = _ := tsum_mul_sum_of_fintype _ _


/-- The edge-deletion consequence of one-endedness. In a locally finite
forest two infinite sides of an occupied edge give two different ends. -/
def HasNoTwoInfiniteSides {d : ℕ} (ω : Configuration d) : Prop :=
  ∀ ⦃u v : Lattice d⦄, ω.Adj u v →
    (tree (ω.deleteEdges {s(u,v)}) v).Infinite →
    (tree (ω.deleteEdges {s(u,v)}) u).Finite

private theorem infinite_side_exists {d : ℕ} {ω : Configuration d} (hω : IsLatticeForest ω)
    (a : Lattice d) (ha : (tree ω a).Infinite) :
    ∃ b, ω.Adj a b ∧ (tree (ω.deleteEdges {s(a,b)}) b).Infinite := by
  by_contra! hn
  apply ha
  let B : Fin d × Bool → Set (Lattice d) := fun i =>
    if ω.Adj a (a + directedStep i) then
      tree (ω.deleteEdges {s(a,a + directedStep i)}) (a + directedStep i) else ∅
  have hB (i : Fin d × Bool) : (B i).Finite := by
    dsimp [B]
    split
    · exact Classical.not_not.mp (hn _ ‹_›)
    · exact Set.finite_empty
  refine ((Set.finite_singleton a).union (Set.finite_iUnion hB)).subset ?_
  intro z hz
  have hr := (mem_tree_iff ω z a).mp hz
  obtain ⟨p,hp,_⟩ := hr.exists_path_of_dist
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ b _ hab p =>
    obtain ⟨i,hi⟩ := (coordinate_neighbour_iff_directedStep a b).mp (hω.2 hab)
    refine Or.inr (Set.mem_iUnion.mpr ⟨i, ?_⟩)
    simp only [B, hi.symm, hab, if_true, mem_tree_iff]
    have hn := hp.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hn
    exact delete_reachable_of_not_mem p hn.1

private theorem exists_exit_for_path {d : ℕ} {ω : Configuration d} (hω : IsLatticeForest ω)
    (hEnd : HasNoTwoInfiniteSides ω) {a b : Lattice d} (p : ω.Walk a b)
    (hp : p.IsPath) (ha : (tree ω a).Infinite) :
    ∃ z ∈ p.support, ∃ y, ω.Adj z y ∧ (tree (ω.deleteEdges {s(z,y)}) y).Infinite ∧
      s(z,y) ∉ p.edges := by
  induction p with
  | nil =>
    obtain ⟨y,hy,hyi⟩ := infinite_side_exists hω _ ha
    exact ⟨_, by simp, y, hy, hyi, by simp⟩
  | @cons a c b hac q ih =>
    have hp' := (Walk.cons_isPath_iff hac q).mp hp
    by_cases hForward : (tree (ω.deleteEdges {s(a,c)}) c).Infinite
    · have hc : (tree ω c).Infinite := (tree_eq_iff_reachable ω a c).mpr hac.reachable ▸ ha
      obtain ⟨z,hz,y,hy,hyi,hn⟩ := ih hp'.1 hc
      refine ⟨z, List.mem_cons_of_mem _ hz, y, hy, hyi, ?_⟩
      rw [Walk.edges_cons, List.mem_cons]
      rintro (he | he)
      · rcases Sym2.eq_iff.mp he with hsame | hrev
        · exact hp'.2 (hsame.1 ▸ hz)
        · rw [he, hrev.2] at hyi
          exact hyi (hEnd hac hForward)
      · exact hn he
    · obtain ⟨y,hy,hyi⟩ := infinite_side_exists hω a ha
      refine ⟨a, by simp, y, hy, hyi, ?_⟩
      rw [Walk.edges_cons, List.mem_cons]
      rintro (he | he)
      · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_,rfl⟩
        · exact hForward hyi
        · exact ω.irrefl hy
      · exact hp'.2 (q.fst_mem_support_of_mem_edges he)

private def firstCutExterior {d : ℕ} (a b u v : Lattice d) : Set (Configuration d) :=
  finitePathThrough a b u ∩ percolatesAt v

private theorem measurableSet_firstCutExterior {d : ℕ} (a b u v : Lattice d) :
    MeasurableSet (firstCutExterior a b u v) :=
  (measurableSet_finitePathThrough a b u).inter (measurableSet_percolatesAt v)

private def openFirstCut {d : ℕ} (a b u v : Lattice d) : Set (Configuration d) :=
  (exteriorConfiguration {s(u,v)} ⁻¹' firstCutExterior a b u v) ∩ {ω | ω.Adj u v}

private theorem measurableSet_openFirstCut {d : ℕ} (a b u v : Lattice d) :
    MeasurableSet (openFirstCut a b u v) :=
  (exteriorMeasurableSpace_le _ _ (measurable_exteriorConfiguration _
    (measurableSet_firstCutExterior a b u v))).inter (measurableSet_edge u v)

private theorem firstCutExterior_not_adj {d : ℕ} {ω : Configuration d}
    {a b u v : Lattice d} (h : ω ∈ firstCutExterior a b u v) :
    ¬ ω.Adj u v := by
  intro huv
  obtain ⟨⟨⟨⟨⟨_,hfin⟩,hReach⟩,_⟩,_⟩,hv⟩ := h
  exact hv ((tree_eq_iff_reachable ω a v).mpr
    ((show ω.Reachable a u from hReach).trans huv.reachable) ▸ hfin)

private theorem ext_firstCut_closed {d : ℕ} (a b u v : Lattice d) :
    (exteriorConfiguration {s(u,v)} ⁻¹' firstCutExterior a b u v) ∩
      {ω | ¬ ω.Adj u v} = firstCutExterior a b u v := by
  ext ω
  constructor
  · rintro ⟨hp,hn⟩
    change exteriorConfiguration {s(u,v)} ω ∈ firstCutExterior a b u v at hp
    rwa [exterior_singleton_eq_self hn] at hp
  · intro hp
    have hn := firstCutExterior_not_adj hp
    refine ⟨?_,hn⟩
    change exteriorConfiguration {s(u,v)} ω ∈ firstCutExterior a b u v
    rwa [exterior_singleton_eq_self hn]

private theorem measure_openFirstCut {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (a b u v : Lattice d) (huv : nearestNeighbour u v) :
    μ (openFirstCut a b u v) = ENNReal.ofReal β * μ (firstCutExterior a b u v) := by
  unfold openFirstCut
  suffices h : μ ((exteriorConfiguration {s(u,v)} ⁻¹' firstCutExterior a b u v) ∩
      {ω | ω.Adj u v}) = ENNReal.ofReal β * μ
      ((exteriorConfiguration {s(u,v)} ⁻¹' firstCutExterior a b u v) ∩ {ω | ¬ ω.Adj u v}) by
    rwa [ext_firstCut_closed] at h
  apply local_odds_singleton hG huv (measurableSet_firstCutExterior a b u v)
  intro ω h
  let H := exteriorConfiguration {s(u,v)} ω
  change H ∈ firstCutExterior a b u v at h
  obtain ⟨⟨⟨⟨⟨_,hfin⟩,hReach⟩,_⟩,_⟩,hv⟩ := h
  have hfu : (tree H u).Finite :=
    (tree_eq_iff_reachable H a u).mpr hReach ▸ hfin
  simp only [ne_eq, wiredExteriorClass_eq_iff]
  rintro (heq | hi)
  · exact hv (heq ▸ hfu)
  · exact hi.1 hfu

private theorem sameInfinite_exists_openFirstCut {d : ℕ} {ω : Configuration d}
    (hω : IsLatticeForest ω) (hEnd : HasNoTwoInfiniteSides ω)
    {a b : Lattice d} (h : ω ∈ sameInfinite a b) :
    ∃ z, ∃ i : Fin d × Bool, ω ∈ openFirstCut a b z (z + directedStep i) := by
  obtain ⟨p,hp,_⟩ := ((tree_eq_iff_reachable ω a b).mp h.1).exists_path_of_dist
  obtain ⟨z,hz,y,hy,hyi,hn⟩ := exists_exit_for_path hω hEnd p hp h.2
  obtain ⟨i,hi⟩ := (coordinate_neighbour_iff_directedStep z y).mp (hω.2 hy)
  refine ⟨z,i,?_⟩
  rw [← hi]
  refine ⟨?_,hy⟩
  change exteriorConfiguration {s(z,y)} ω ∈ firstCutExterior a b z y
  rw [exterior_singleton]
  let H := ω.deleteEdges {s(z,y)}
  let q : H.Walk a b := p.toDeleteEdge s(z,y) hn
  have hqp : q.IsPath := Walk.IsPath.toDeleteEdges ω _ hp _
  have hs : q.support = p.support := Walk.support_transfer _ _
  have hReach : H.Reachable a z := ⟨q.takeUntil z (by rwa [hs])⟩
  have hFin : H ∈ sameFinite a b := by
    refine ⟨(tree_eq_iff_reachable H a b).mpr ⟨q⟩, ?_⟩
    rw [(tree_eq_iff_reachable H a z).mpr hReach]
    exact hEnd hy hyi
  refine ⟨(finitePathThrough_iff_mem_support ?_ hFin ⟨q,hqp⟩).mpr (by rwa [hs]), hyi⟩
  intro a c hc
  exact hω.1 _ (hc.mapLe (ω.deleteEdges_le _))

private theorem openFirstCut_parts {d : ℕ} {ω : Configuration d} {a b u v : Lattice d}
    (h : ω ∈ openFirstCut a b u v) :
    ω.Adj u v ∧ ω.deleteEdges {s(u,v)} ∈ finitePathThrough a b u ∧
      (tree (ω.deleteEdges {s(u,v)}) v).Infinite := by
  rcases h with ⟨he,hAdj⟩
  change exteriorConfiguration {s(u,v)} ω ∈ firstCutExterior a b u v at he
  rw [exterior_singleton] at he
  exact ⟨hAdj,he.1,he.2⟩

private theorem openFirstCut_sameInfinite {d : ℕ} {ω : Configuration d} {a b u v : Lattice d}
    (h : ω ∈ openFirstCut a b u v) : ω ∈ sameInfinite a b := by
  obtain ⟨huv,hP,hI⟩ := openFirstCut_parts h
  have hSub := ω.deleteEdges_le {s(u,v)}
  have ha : ω.Reachable a u := (show (ω.deleteEdges {s(u,v)}).Reachable a u from hP.1.1.2).mono hSub
  have hab : ω.Reachable a b :=
    ((tree_eq_iff_reachable _ a b).mp hP.1.1.1.1).mono hSub
  refine ⟨(tree_eq_iff_reachable ω a b).mpr hab, ?_⟩
  rw [(tree_eq_iff_reachable ω a v).mpr (ha.trans huv.reachable)]
  exact hI.mono (tree_mono hSub v)

private theorem finitePathThrough_reachable_in_subgraph {d : ℕ}
    {ω H K : Configuration d} (hω : ω.IsAcyclic)
    (hH : @LE.le (SimpleGraph (Lattice d)) _ H ω)
    (hK : @LE.le (SimpleGraph (Lattice d)) _ K ω) {a b u : Lattice d}
    (hu : H ∈ finitePathThrough a b u) (hab : K.Reachable a b) : K.Reachable a u := by
  have hAcyclic : H.IsAcyclic := fun _ _ hc => hω _ (hc.mapLe hH)
  obtain ⟨p,hp,_⟩ := ((tree_eq_iff_reachable H a b).mp hu.1.1.1.1).exists_path_of_dist
  obtain ⟨q,hq,_⟩ := hab.exists_path_of_dist
  have hs : p.mapLe hH = q.mapLe hK := congrArg Subtype.val
    (hω.path_unique ⟨p.mapLe hH,hp.mapLe hH⟩ ⟨q.mapLe hK,hq.mapLe hK⟩)
  have hu' := (finitePathThrough_iff_mem_support hAcyclic hu.1.1.1 ⟨p,hp⟩).mp hu
  have hsupp {G G' : SimpleGraph (Lattice d)} (h : G ≤ G') (r : G.Walk a b) :
      (r.mapLe h).support = r.support := by
    rw [Walk.support_map]
    exact List.map_id _
  have hu'' : u ∈ q.support := by rwa [← hsupp hK q, ← hs, hsupp hH p]
  exact ⟨q.takeUntil u hu''⟩

private theorem tree_deleted_edge_subset {d : ℕ} {ω : Configuration d}
    {x u v : Lattice d} (hu : ¬ ω.Reachable x u) :
    tree ω x ⊆ tree (ω.deleteEdges {s(u,v)}) x := by
  intro y hy
  obtain ⟨p⟩ := (mem_tree_iff ω y x).mp hy
  apply (mem_tree_iff _ y x).mpr
  refine delete_reachable_of_not_mem p ?_
  intro he
  exact hu ⟨p.takeUntil u (p.fst_mem_support_of_mem_edges he)⟩

/-- At most one oriented edge can cut a finite path from infinity. -/
private theorem openFirstCut_unique {d : ℕ} {ω : Configuration d} (hω : ω.IsAcyclic)
    {a b u v u' v' : Lattice d} (h₁ : ω ∈ openFirstCut a b u v)
    (h₂ : ω ∈ openFirstCut a b u' v') : u = u' ∧ v = v' := by
  obtain ⟨_,hp₁,hi₁⟩ := openFirstCut_parts h₁
  obtain ⟨ha₂,hp₂,hi₂⟩ := openFirstCut_parts h₂
  let H : Configuration d := ω.deleteEdges {s(u,v)}
  let K : Configuration d := ω.deleteEdges {s(u',v')}
  have hH := ω.deleteEdges_le {s(u,v)}
  have hK := ω.deleteEdges_le {s(u',v')}
  have hFinite : (tree H a).Finite := hp₁.1.1.1.2
  by_cases he : s(u,v) = s(u',v')
  · rcases Sym2.eq_iff.mp he with heq | ⟨hu,hv⟩
    · exact heq
    · exfalso
      change (tree (ω.deleteEdges {s(u',v')}) v').Infinite at hi₂
      rw [← he, ← hu] at hi₂
      exact hi₂ ((tree_eq_iff_reachable H a u).mpr hp₁.1.1.2 ▸ hFinite)
  · exfalso
    have ha'u : K.Reachable a u := finitePathThrough_reachable_in_subgraph hω hH hK hp₁
      ((tree_eq_iff_reachable K a b).mp hp₂.1.1.1.1)
    have hau' : H.Reachable a u' := finitePathThrough_reachable_in_subgraph hω hK hH hp₂
      ((tree_eq_iff_reachable H a b).mp hp₁.1.1.1.1)
    have ha' : H.Adj u' v' := deleteEdges_adj.mpr ⟨ha₂, by simpa using Ne.symm he⟩
    have h' : (tree H v').Finite :=
      (tree_eq_iff_reachable H a v').mpr (hau'.trans ha'.reachable) ▸ hFinite
    have hn : ¬ K.Reachable v' u := by
      intro h
      exact hi₂ ((tree_eq_iff_reachable K a v').mpr (ha'u.trans h.symm) ▸ hp₂.1.1.1.2)
    have hLe : K.deleteEdges {s(u,v)} ≤ H := fun _ _ hij =>
      deleteEdges_adj.mpr ⟨hK (deleteEdges_adj.mp hij).1, (deleteEdges_adj.mp hij).2⟩
    exact hi₂ (h'.subset ((tree_deleted_edge_subset (v := v) hn).trans (tree_mono hLe v')))

private theorem openFirstCut_count {d : ℕ} {ω : Configuration d} (hω : IsLatticeForest ω)
    (hEnd : HasNoTwoInfiniteSides ω) (a b : Lattice d) :
    (∑' k : Lattice d × (Fin d × Bool),
      (openFirstCut a b k.1 (k.1 + directedStep k.2)).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
        (sameInfinite a b).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  let A (k : Lattice d × (Fin d × Bool)) := openFirstCut a b k.1 (k.1 + directedStep k.2)
  by_cases h : ω ∈ sameInfinite a b
  · obtain ⟨u,i,hi⟩ := sameInfinite_exists_openFirstCut hω hEnd h
    have hnot (k : Lattice d × (Fin d × Bool)) (hk : k ≠ (u,i)) : ω ∉ A k := by
      intro hm
      obtain ⟨h₁,h₂⟩ := openFirstCut_unique hω.1 hm hi
      apply hk
      refine Prod.ext h₁ (directedStep_injective ?_)
      rw [h₁] at h₂
      exact add_left_cancel h₂
    rw [tsum_eq_single (u,i) (fun k hk => Set.indicator_of_not_mem (hnot k hk) _),
      Set.indicator_of_mem hi, Set.indicator_of_mem h]
  · have hnot (k : Lattice d × (Fin d × Bool)) :
        (A k).indicator (fun _ => (1 : ℝ≥0∞)) ω = 0 :=
      Set.indicator_of_not_mem (fun hm => h (openFirstCut_sameInfinite hm)) _
    change (∑' k, (A k).indicator (fun _ => (1 : ℝ≥0∞)) ω) = _
    simp only [hnot, tsum_zero, Set.indicator_of_not_mem h]

/-- Removing the unique edge toward infinity leaves the entire old path in
its finite component. Single-edge Gibbs odds give the identity. -/
theorem IsWiredGibbs.firstCutIdentity {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (hEnd : ∀ᵐ ω ∂μ, HasNoTwoInfiniteSides ω)
    (a b : Lattice d) :
    μ (sameInfinite a b) = ENNReal.ofReal β * finitePathBoundaryMass μ a b := by
  let A (k : Lattice d × (Fin d × Bool)) := openFirstCut a b k.1 (k.1 + directedStep k.2)
  let I (k : Lattice d × (Fin d × Bool)) := (A k).indicator (fun _ => (1 : ℝ≥0∞))
  have hA (k : Lattice d × (Fin d × Bool)) : MeasurableSet (A k) :=
    measurableSet_openFirstCut a b _ _
  calc
    μ (sameInfinite a b) = ∫⁻ ω, (sameInfinite a b).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ :=
      (lintegral_indicator_one (measurableSet_sameInfinite a b)).symm
    _ = ∫⁻ ω, ∑' k, I k ω ∂μ := lintegral_congr_ae <| by
      filter_upwards [hG.2.2.1, hEnd] with ω hω hE
      exact (openFirstCut_count hω hE a b).symm
    _ = ∑' k, ∫⁻ ω, I k ω ∂μ :=
      lintegral_tsum (fun k => (measurable_const.indicator (hA k)).aemeasurable)
    _ = ∑' k, μ (A k) := tsum_congr (fun k => lintegral_indicator_one (hA k))
    _ = (∑' k : Lattice d × (Fin d × Bool), ENNReal.ofReal β *
          μ (firstCutExterior a b k.1 (k.1 + directedStep k.2))) := by
      apply tsum_congr
      intro k
      exact measure_openFirstCut hG a b k.1 (k.1 + directedStep k.2)
        ((coordinate_neighbour_iff_directedStep _ _).mpr ⟨k.2,rfl⟩)
    _ = _ := tsum_mul_sum_of_fintype _ _

/-- The inequality used in the quantitative two-point estimate. -/
theorem IsWiredGibbs.firstCutBound {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (hEnd : ∀ᵐ ω ∂μ, HasNoTwoInfiniteSides ω)
    (a b : Lattice d) :
    μ (sameInfinite a b) ≤ ENNReal.ofReal β * finitePathBoundaryMass μ a b :=
  (hG.firstCutIdentity hEnd a b).le

end ArborealGas
