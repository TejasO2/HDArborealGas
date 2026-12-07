import ArborealGas.BoundaryEdgeCounting
import ArborealGas.WiredFieldMerge

/-! # The retained part of the pressure partition function

After removing all candidates incident with the boundary, the surviving
physical candidates join strictly interior vertices. Their exterior
classes are singletons. The wired admissibility constraint is therefore
exactly ordinary acyclicity on the retained edges.
-/

namespace ArborealGas

open SimpleGraph
open scoped BigOperators Sym2
attribute [local instance] Classical.propDecidable

private theorem fromEdgeSet_map_embedding {V W : Type*} (e : V ↪ W) (A : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet (Sym2.map e '' A) = (SimpleGraph.fromEdgeSet A).map e := by
  ext u v
  rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.map_adj]
  constructor
  · rintro ⟨⟨p, hp, he⟩, huv⟩
    induction p using Sym2.ind with
    | _ x y =>
      change s(e x, e y) = s(u, v) at he
      rw [Sym2.mk_eq_mk_iff] at he
      simp only [Prod.mk.injEq, Prod.swap_prod_mk] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, y, ⟨hp, fun h => huv (congrArg e h)⟩, rfl, rfl⟩
      · exact ⟨y, x, (SimpleGraph.fromEdgeSet A).symm
          ⟨hp, fun h => huv (congrArg e h).symm⟩, rfl, rfl⟩
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    exact ⟨⟨s(x, y), hxy.1, rfl⟩, fun he => hxy.2 (e.injective he)⟩

private theorem lift_map_walk {V W : Type*} (e : V ↪ W) (G : SimpleGraph V)
    {u v : W} (p : (G.map e).Walk u v) :
    ∀ a b : V, ∀ ha : e a = u, ∀ hb : e b = v,
      ∃ q : G.Walk a b, q.map (SimpleGraph.Embedding.map e G).toHom = p.copy ha.symm hb.symm := by
  induction p with
  | @nil u =>
      intro a b ha hb
      have h : a = b := e.injective (ha.trans hb.symm)
      subst b
      subst u
      exact ⟨.nil, rfl⟩
  | @cons u w v h p ih =>
      intro a b ha hb
      obtain ⟨x, y, hxy, hx, hy⟩ := h
      have hxa : x = a := e.injective (hx.trans ha.symm)
      subst x
      subst u
      subst w
      subst v
      obtain ⟨q, hq⟩ := ih y b rfl rfl
      exact ⟨.cons hxy q, by simpa using congrArg (Walk.cons (show (G.map e).Adj (e a) (e y)
        from ⟨a, y, hxy, rfl, rfl⟩)) hq⟩

private theorem isAcyclic_map_embedding_iff {V W : Type*} (e : V ↪ W) (G : SimpleGraph V) :
    (G.map e).IsAcyclic ↔ G.IsAcyclic := by
  constructor
  · intro h a p hp
    exact h (p.map (SimpleGraph.Embedding.map e G).toHom) (hp.map e.injective)
  · intro h a p hp
    have ha : ∃ b, e b = a := by
      cases p with
      | nil => exact (hp.not_of_nil).elim
      | cons hadj _ =>
          obtain ⟨b, _, _, hb, _⟩ := hadj
          exact ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := ha
    obtain ⟨q, hq⟩ := lift_map_walk e G p b b rfl rfl
    have hq' : (q.map (SimpleGraph.Embedding.map e G).toHom).IsCycle := by simpa [hq] using hp
    exact h q ((Walk.map_isCycle_iff_of_injective e.injective).mp hq')

/-- In a retained configuration the wired quotient does not identify any
endpoints of the surviving candidates. -/
theorem wiredAdmissible_iff_acyclic_of_core {d m : ℕ} {ω : Configuration d}
    (hω : IsLatticeForest ω) (B : Finset (Sym2 (Lattice d)))
    (hB : B ⊆ boxEdges d m)
    (hInterior : ∀ e ∈ B, ∀ a ∈ e, a ∈ boxInterior d m) :
    wiredAdmissible (boxEdges d m) B ω ↔ (SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d)))).IsAcyclic := by
  classical
  let emb : Lattice d ↪ Option (Set (Lattice d)) :=
    ⟨fun a => some {a}, fun a b he => Set.singleton_injective (Option.some.inj he)⟩
  have he (e : Sym2 (Lattice d)) (he : e ∈ B) :
      wiredEdgeImage (boxEdges d m) ω e = Sym2.map emb e := by
    induction e using Sym2.ind with
    | _ a b =>
      change s(wiredExteriorClass (boxEdges d m) ω a, wiredExteriorClass (boxEdges d m) ω b) =
        s(emb a, emb b)
      rw [wiredExteriorClass_of_mem_boxInterior hω
          (hInterior _ he _ (Sym2.mem_mk_left a b)),
        wiredExteriorClass_of_mem_boxInterior hω
          (hInterior _ he _ (Sym2.mem_mk_right a b))]
      rfl
  have hi : wiredEdgeImage (boxEdges d m) ω '' (↑B : Set (Sym2 (Lattice d))) = Sym2.map emb '' (↑B : Set (Sym2 (Lattice d))) :=
    Set.image_congr he
  unfold wiredAdmissible
  rw [hi, fromEdgeSet_map_embedding, isAcyclic_map_embedding_iff]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · intro e h_e
    rw [he e h_e, Sym2.isDiag_map emb.injective]
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.isDiag_iff_proj_eq]
      intro hab
      change a = b at hab
      subst b
      obtain ⟨i, hi, _⟩ := (mem_boxEdges.mp (hB h_e)).2.2
      simp at hi
  · intro a ha b hb hab
    rw [he a ha, he b hb] at hab
    exact Sym2.map.injective emb.injective hab


/-- The torus bulk graph whose occupied labels are given by representatives. -/
noncomputable def torusBulkFromLabels (scale : TorusScale) (d n : ℕ)
    (B : Finset (Sym2 (Lattice d))) : SimpleGraph (TorusSite scale d n) :=
  SimpleGraph.fromEdgeSet (Sym2.map (torusSite scale n) '' (↑B : Set (Sym2 (Lattice d))))

private def representativeEmbedding (scale : TorusScale) (d n : ℕ) :
    TorusSite scale d n ↪ Lattice d :=
  ⟨torusRepresentative scale n, (show Function.LeftInverse (torusSite scale n)
    (torusRepresentative scale n) from torusSite_representative scale n).injective⟩

private theorem representative_edge_image (scale : TorusScale) {d n : ℕ}
    {B : Finset (Sym2 (Lattice d))} (hB : B ⊆ torusBoxEdges scale d n) :
    Sym2.map (representativeEmbedding scale d n) ''
      (Sym2.map (torusSite scale n) '' (↑B : Set (Sym2 (Lattice d)))) = ↑B := by
  rw [Set.image_image]
  calc
    _ = id '' (↑B : Set (Sym2 (Lattice d))) := by
      refine Set.image_congr ?_
      intro p hp
      induction p using Sym2.ind with
      | _ a b =>
        have hab := (mem_torusBoxEdges scale n).mp (hB hp)
        change s(torusRepresentative scale n (torusSite scale n a),
          torusRepresentative scale n (torusSite scale n b)) = s(a, b)
        rw [torusRepresentative_site_of_mem scale n hab.1,
          torusRepresentative_site_of_mem scale n hab.2.1]
    _ = _ := Set.image_id _

private theorem fromEdgeSet_eq_map_torusBulkFromLabels (scale : TorusScale) {d n : ℕ}
    {B : Finset (Sym2 (Lattice d))} (hB : B ⊆ torusBoxEdges scale d n) :
    SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d))) =
      (torusBulkFromLabels scale d n B).map (representativeEmbedding scale d n) := by
  rw [torusBulkFromLabels, ← fromEdgeSet_map_embedding, representative_edge_image scale hB]

theorem torusBulkFromLabels_acyclic_iff (scale : TorusScale) {d n : ℕ}
    {B : Finset (Sym2 (Lattice d))} (hB : B ⊆ torusBoxEdges scale d n) :
    (torusBulkFromLabels scale d n B).IsAcyclic ↔
      (SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d)))).IsAcyclic := by
  rw [fromEdgeSet_eq_map_torusBulkFromLabels scale hB, isAcyclic_map_embedding_iff]

/-- The retained wired bulk weight agrees with the ordinary torus bulk
weight on the corresponding graph. -/
theorem wiredWeight_eq_torusBulkWeight_of_core (scale : TorusScale) {d n : ℕ}
    (β : ℝ) {ω : Configuration d} (hω : IsLatticeForest ω)
    {B : Finset (Sym2 (Lattice d))} (hB : B ⊆ boxCoreEdges d (scale.side n)) :
    wiredWeight β (boxEdges d (scale.side n)) B ω =
      if (torusBulkFromLabels scale d n B).IsAcyclic then β ^ B.card else 0 := by
  classical
  have hb := hB.trans (boxCoreEdges_subset_boxEdges d (scale.side n))
  rw [wiredWeight, wiredAdmissible_iff_acyclic_of_core hω B hb (fun e he _ ha =>
    boxCoreEdges_endpoints (hB he) ha), ← torusBulkFromLabels_acyclic_iff scale
    (hb.trans (boxEdges_subset_torusBoxEdges scale d n))]

/-- At fixed retained edges, discarding the exterior can only increase the
constant-field factor, since this may split a class meeting the box. -/
theorem wiredFieldWeight_replace_le_fromEdgeSet {d : ℕ}
    (V : Finset (Lattice d)) (E B : Finset (Sym2 (Lattice d))) {h : ℝ} (hh : 0 ≤ h)
    (ω : Configuration d) :
    wiredFieldWeight V h (replaceInterior E B ω) ≤
      wiredFieldWeight V h (SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d)))) :=
  wiredFieldWeight_antitone V hh le_sup_right


private theorem reachable_map_embedding_iff {V W : Type*} (G : SimpleGraph V)
    (e : V ↪ W) {a b : V} : (G.map e).Reachable (e a) (e b) ↔ G.Reachable a b := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨q, _⟩ := lift_map_walk e G p a b rfl rfl
    exact ⟨q⟩
  · exact fun h => h.map (SimpleGraph.Embedding.map e G).toHom

private theorem map_walk_end_mem_range {V W : Type*} (G : SimpleGraph V) (e : V ↪ W)
    {a b : W} (p : (G.map e).Walk a b) (ha : a ∈ Set.range e) : b ∈ Set.range e := by
  induction p with
  | nil => exact ha
  | cons h p ih =>
    obtain ⟨_, y, _, _, hy⟩ := h
    exact ih ⟨y, hy⟩

private theorem finite_tree_of_map {d : ℕ} {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : V ↪ Lattice d) (a : V) :
    (tree (G.map e) (e a)).Finite := by
  refine (Set.finite_range e).subset ?_
  intro b hb
  have h : (G.map e).Reachable (e a) b := by
    have he := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hb
    rw [SimpleGraph.ConnectedComponent.eq] at he
    exact he.symm
  obtain ⟨p⟩ := h
  exact map_walk_end_mem_range G e p ⟨a, rfl⟩

private theorem classFieldWeight_le_of_refinement {A X Y : Type*} [Nonempty A]
    [DecidableEq X] [DecidableEq Y] (V : Finset A) (old : A → X) (new : A → Y)
    {h : ℝ} (hh : 0 ≤ h)
    (hn : ∀ a ∈ V, ∀ b ∈ V, old a = old b → new a = new b) :
    classFieldWeight V new h ≤ classFieldWeight V old h := by
  classical
  let merge (c : X) := if hc : ∃ a ∈ V, old a = c then new hc.choose else new (Classical.choice inferInstance)
  have hm (a : A) (ha : a ∈ V) : (merge ∘ old) a = new a := by
    have he : ∃ b ∈ V, old b = old a := ⟨a, ha, rfl⟩
    change (if hc : ∃ a' ∈ V, old a' = old a then new hc.choose else _) = _
    rw [dif_pos he]
    exact hn _ he.choose_spec.1 a ha he.choose_spec.2
  rw [← classFieldWeight_congr V hm]
  exact classFieldWeight_merge_le V old merge hh

private theorem classFieldWeight_eq_of_same_partition {A X Y : Type*} [Nonempty A]
    [DecidableEq X] [DecidableEq Y] (V : Finset A) (f : A → X) (g : A → Y)
    {h : ℝ} (hh : 0 ≤ h)
    (hn : ∀ a ∈ V, ∀ b ∈ V, f a = f b ↔ g a = g b) :
    classFieldWeight V f h = classFieldWeight V g h :=
  le_antisymm (classFieldWeight_le_of_refinement V g f hh (fun a ha b hb => (hn a ha b hb).mpr))
    (classFieldWeight_le_of_refinement V f g hh (fun a ha b hb => (hn a ha b hb).mp))

private theorem classFieldWeight_image_of_embedding {A X Y : Type*}
    [DecidableEq X] [DecidableEq Y] (V : Finset A) (e : A ↪ X) (f : X → Y) (h : ℝ) :
    classFieldWeight (V.image e) f h = classFieldWeight V (f ∘ e) h := by
  classical
  unfold classFieldWeight
  rw [Finset.image_image]
  refine Finset.prod_congr rfl fun y _ => ?_
  congr 2
  have he : (V.image e).filter (fun a => f a = y) =
      (V.filter (fun a => f (e a) = y)).image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hf⟩
      exact ⟨a, ⟨ha, hf⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hf⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hf⟩
  rw [he, Finset.card_image_of_injective _ e.injective]
  rfl

private theorem univ_image_representative (scale : TorusScale) (d n : ℕ) :
    Finset.univ.image (representativeEmbedding scale d n) = boxSites d (scale.side n) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ torusRepresentative_mem_boxSites scale n x,
    fun ha => ⟨torusSite scale n a, torusRepresentative_site_of_mem scale n ha⟩⟩

/-- Component factors are unchanged by taking canonical representatives.
The noncore vertices are isolated and still carry their own marks. -/
theorem wiredFieldWeight_fromEdgeSet_eq_torusClassWeight (scale : TorusScale) {d n : ℕ}
    {B : Finset (Sym2 (Lattice d))} (hB : B ⊆ torusBoxEdges scale d n)
    {h : ℝ} (hh : 0 ≤ h) :
    wiredFieldWeight (boxSites d (scale.side n)) h
      (SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d)))) =
    classFieldWeight Finset.univ (torusBulkFromLabels scale d n B).connectedComponentMk h := by
  classical
  let T := torusBulkFromLabels scale d n B
  let e := representativeEmbedding scale d n
  let V := boxSites d (scale.side n)
  let G : Configuration d := T.map e
  have hV : (Finset.univ : Finset (TorusSite scale d n)).image e = V :=
    univ_image_representative scale d n
  have he (a : TorusSite scale d n) : e a ∈ V := by
    rw [← hV]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hw (a : TorusSite scale d n) : G ∉ percolatesAt (e a) :=
    (finite_tree_of_map T e a).not_infinite
  rw [fromEdgeSet_eq_map_torusBulkFromLabels scale hB,
    wiredFieldWeight_eq_classFieldWeight]
  let cls := augmentedSection V G
  change classFieldWeight V cls h = classFieldWeight Finset.univ T.connectedComponentMk h
  rw [← hV, classFieldWeight_image_of_embedding]
  apply classFieldWeight_eq_of_same_partition _ _ _ hh
  intro a _ b _
  change augmentedSection V G (e a) = augmentedSection V G (e b) ↔
    T.connectedComponentMk a = T.connectedComponentMk b
  rw [augmentedSection_eq_iff_of_mem G V (he a), wiredAugmentedClass_eq_iff,
    tree_eq_iff_reachable, SimpleGraph.ConnectedComponent.eq]
  simp only [hw, false_and, or_false]
  exact reachable_map_embedding_iff T e


private theorem map_torusBoxEdges (scale : TorusScale) (d n : ℕ) :
    Sym2.map (torusSite scale n) '' (↑(torusBoxEdges scale d n) : Set (Sym2 (Lattice d))) =
      (torusGraph scale d n).edgeSet := by
  rw [← Finset.coe_image, image_torusBoxEdges, SimpleGraph.coe_edgeFinset]

private theorem torusLabel_image_subset (scale : TorusScale) {d n : ℕ}
    {B : Finset (Sym2 (Lattice d))} (hB : B ⊆ torusBoxEdges scale d n) :
    Sym2.map (torusSite scale n) '' (↑B : Set (Sym2 (Lattice d))) ⊆
      (torusGraph scale d n).edgeSet := by
  rw [← map_torusBoxEdges]
  exact Set.image_mono hB

private theorem torusBulkFromLabels_edgeSet (scale : TorusScale) {d n : ℕ}
    {B : Finset (Sym2 (Lattice d))} (hB : B ⊆ torusBoxEdges scale d n) :
    (torusBulkFromLabels scale d n B).edgeSet =
      Sym2.map (torusSite scale n) '' (↑B : Set (Sym2 (Lattice d))) := by
  unfold torusBulkFromLabels
  rw [edgeSet_fromEdgeSet]
  ext e
  exact and_iff_left_of_imp (fun he =>
    (torusGraph scale d n).not_isDiag_of_mem_edgeSet (torusLabel_image_subset scale hB he))

theorem torusBulkFromLabels_le (scale : TorusScale) {d n : ℕ}
    {B : Finset (Sym2 (Lattice d))} (hB : B ⊆ torusBoxEdges scale d n) :
    torusBulkFromLabels scale d n B ≤ torusGraph scale d n := by
  rw [← edgeSet_subset_edgeSet, torusBulkFromLabels_edgeSet scale hB]
  exact torusLabel_image_subset scale hB

theorem torusBulkFromLabels_ncard (scale : TorusScale) {d n : ℕ}
    {B : Finset (Sym2 (Lattice d))} (hB : B ⊆ torusBoxEdges scale d n) :
    (torusBulkFromLabels scale d n B).edgeSet.ncard = B.card := by
  rw [torusBulkFromLabels_edgeSet scale hB, Set.ncard_image_of_injOn, Set.ncard_coe_Finset]
  exact (torusBoxEdgeMap_injOn scale d n).mono hB

theorem torusBulkFromLabels_inj (scale : TorusScale) {d n : ℕ}
    {A B : Finset (Sym2 (Lattice d))} (hA : A ⊆ torusBoxEdges scale d n)
    (hB : B ⊆ torusBoxEdges scale d n)
    (he : torusBulkFromLabels scale d n A = torusBulkFromLabels scale d n B) : A = B := by
  have hes := congrArg SimpleGraph.edgeSet he
  rw [torusBulkFromLabels_edgeSet scale hA, torusBulkFromLabels_edgeSet scale hB] at hes
  have him := congrArg (Set.image (Sym2.map (representativeEmbedding scale d n))) hes
  rw [representative_edge_image scale hA, representative_edge_image scale hB] at him
  exact Finset.coe_injective him

theorem torusBulkFromLabels_surj (scale : TorusScale) {d n : ℕ}
    (G : SimpleGraph (TorusSite scale d n)) (hG : G ≤ torusGraph scale d n) :
    ∃ B ⊆ torusBoxEdges scale d n, torusBulkFromLabels scale d n B = G := by
  classical
  let B := G.edgeFinset.image (Sym2.map (torusRepresentative scale n))
  have hB : B ⊆ torusBoxEdges scale d n := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    induction e using Sym2.ind with
    | _ x y =>
      have hx : G.Adj x y := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he)
      exact (mem_torusBoxEdges scale n).mpr ⟨torusRepresentative_mem_boxSites scale n x,
        torusRepresentative_mem_boxSites scale n y,
          by simpa only [torusSite_representative] using hG hx⟩
  refine ⟨B, hB, ?_⟩
  unfold torusBulkFromLabels
  rw [show (↑B : Set (Sym2 (Lattice d))) =
    Sym2.map (torusRepresentative scale n) '' G.edgeSet by
      simp only [B, Finset.coe_image, SimpleGraph.coe_edgeFinset], Set.image_image]
  have heq : (fun e => Sym2.map (torusSite scale n) (Sym2.map (torusRepresentative scale n) e)) =
      (id : Sym2 (TorusSite scale d n) → _) := by
    funext e
    induction e using Sym2.ind with
    | _ x y =>
      change s(torusSite scale n (torusRepresentative scale n x),
        torusSite scale n (torusRepresentative scale n y)) = s(x, y)
      rw [torusSite_representative, torusSite_representative]
  rw [heq, Set.image_id, SimpleGraph.fromEdgeSet_edgeSet]

end ArborealGas
