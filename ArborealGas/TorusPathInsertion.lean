import ArborealGas.TorusPaths
import ArborealGas.ForestEdits

/-! Insert prescribed unmarked paths in the finite torus forest. -/

namespace ArborealGas

open SimpleGraph
open scoped BigOperators Sym2

private theorem some_reachable_iff_bulk_of_unmarked {V : Type*}
    {G : SimpleGraph (Option V)} {a b : V} (ha : torusUnmarked G a) :
    G.Reachable (some a) (some b) ↔ (torusBulk G).Reachable a b := by
  constructor
  · intro hr
    let P : Option V → Prop := fun
      | none => False
      | some x => (torusBulk G).Reachable a x
    have hstep : ∀ ⦃u v⦄, G.Adj u v → P u → P v := by
      intro u v huv hu
      cases u with
      | none => exact hu.elim
      | some u =>
        cases v with
        | none => exact ha u hu huv
        | some v => exact hu.trans (show (torusBulk G).Adj u v from huv).reachable
    exact reachable_preserves P hstep hr Reachable.rfl
  · exact fun h => h.map (SimpleGraph.Hom.comap some G)

private def torusBulkEmbedding (scale : TorusScale) (d n : ℕ) :
    torusGraph scale d n →g markedTorusGraph scale d n where
  toFun := some
  map_rel' h := h

private def enlargeTorusPath {d n : ℕ} {scale : TorusScale}
    {a b : TorusSite scale d n} (p : (torusGraph scale d n).Walk a b) :
    (markedTorusGraph scale d n).Walk (some a) (some b) :=
  p.map (torusBulkEmbedding scale d n)

private theorem enlargeTorusPath_support {d n : ℕ} {scale : TorusScale}
    {a b : TorusSite scale d n} (p : (torusGraph scale d n).Walk a b) :
    (enlargeTorusPath p).support = p.support.map some :=
  Walk.support_map (torusBulkEmbedding scale d n) p

private theorem enlargeTorusPath_isPath {d n : ℕ} {scale : TorusScale}
    {a b : TorusSite scale d n} {p : (torusGraph scale d n).Walk a b} (hp : p.IsPath) :
    (enlargeTorusPath p).IsPath :=
  Walk.map_isPath_of_injective (f := torusBulkEmbedding scale d n) (Option.some_injective _) hp

private def insertTorusPath {d n : ℕ} {scale : TorusScale} {a b : TorusSite scale d n}
    (G : SimpleGraph (Option (TorusSite scale d n))) (p : (torusGraph scale d n).Walk a b) :
    SimpleGraph (Option (TorusSite scale d n)) :=
  G ⊔ fromEdgeSet (enlargeTorusPath p).edgeSet

private theorem insertTorusPath_bulk {d n : ℕ} {scale : TorusScale}
    {a b : TorusSite scale d n} (G : SimpleGraph (Option (TorusSite scale d n)))
    (p : (torusGraph scale d n).Walk a b) :
    torusBulk (insertTorusPath G p) = torusBulk G ⊔ fromEdgeSet p.edgeSet := by
  ext u v
  have ex {u v : TorusSite scale d n} :
      s(some u, some v) ∈ (enlargeTorusPath p).edges ↔ s(u, v) ∈ p.edges := by
    rw [enlargeTorusPath, Walk.edges_map]
    constructor
    · rintro h
      obtain ⟨e, he, heq⟩ := List.mem_map.mp h
      have einj := Sym2.map.injective (Option.some_injective (TorusSite scale d n))
      change Sym2.map some e = Sym2.map some s(u, v) at heq
      rwa [einj heq] at he
    · exact fun h => List.mem_map.mpr ⟨s(u, v), h, rfl⟩
  simp only [insertTorusPath, torusBulk, SimpleGraph.comap_adj, SimpleGraph.sup_adj,
    fromEdgeSet_adj, Walk.mem_edgeSet, ne_eq, Option.some.injEq, ex]

private theorem insertTorusPath_ghost {d n : ℕ} {scale : TorusScale}
    {a b : TorusSite scale d n} (G : SimpleGraph (Option (TorusSite scale d n)))
    (p : (torusGraph scale d n).Walk a b) (x : TorusSite scale d n) :
    (insertTorusPath G p).Adj (some x) none ↔ G.Adj (some x) none := by
  have hnone : none ∉ (enlargeTorusPath p).support := by
    simp [enlargeTorusPath_support]
  constructor
  · rintro (h | h)
    · exact h
    · exact (hnone ((enlargeTorusPath p).snd_mem_support_of_mem_edges h.1)).elim
  · exact Or.inl

/-- Occupation of finite disjoint unmarked components lets one insert the
edges of a path with one factor β per edge, keeping the ghost marks fixed. -/
private theorem insertTorusPath_spec {d n : ℕ} {scale : TorusScale}
    {a b : TorusSite scale d n} (G : SimpleGraph (Option (TorusSite scale d n)))
    (p : (torusGraph scale d n).Walk a b) (hp : p.IsPath)
    (hG : G ≤ markedTorusGraph scale d n) (hacyclic : G.IsAcyclic)
    (hmark : ∀ u ∈ p.support, torusUnmarked G u)
    (hsep : ∀ u ∈ p.support, ∀ v ∈ p.support, (torusBulk G).Reachable u v → u = v) :
    insertTorusPath G p ≤ markedTorusGraph scale d n ∧
      (insertTorusPath G p).IsAcyclic ∧
      torusUnmarked (insertTorusPath G p) a := by
  have hhost : insertTorusPath G p ≤ markedTorusGraph scale d n := by
    apply sup_le hG
    intro u v huv
    exact (SimpleGraph.mem_edgeSet _).mp ((enlargeTorusPath p).edges_subset_edgeSet huv.1)
  have hsupp := enlargeTorusPath_support p
  have hac : (insertTorusPath G p).IsAcyclic := by
    apply acyclic_sup_path_of_separate hacyclic (enlargeTorusPath p)
      (enlargeTorusPath_isPath hp)
    intro u hu v hv huv
    rw [hsupp] at hu hv
    obtain ⟨u', hu', heqU⟩ := List.mem_map.mp hu
    obtain ⟨v', hv', heqV⟩ := List.mem_map.mp hv
    subst u
    subst v
    exact congrArg some (hsep u' hu' v' hv'
      ((some_reachable_iff_bulk_of_unmarked (hmark u' hu')).mp huv))
  refine ⟨hhost, hac, ?_⟩
  rw [torusUnmarked_iff_not_ghost_reachable]
  let P : Option (TorusSite scale d n) → Prop := fun x => ¬ G.Reachable x none
  have hstep : ∀ ⦃u v⦄, (insertTorusPath G p).Adj u v → P u → P v := by
    intro u v huv hu
    rcases huv with h | h
    · exact fun hv => hu (h.reachable.trans hv)
    · have hv := (enlargeTorusPath p).snd_mem_support_of_mem_edges h.1
      rw [hsupp] at hv
      obtain ⟨v', hv', heqV⟩ := List.mem_map.mp hv
      subst v
      exact (torusUnmarked_iff_not_ghost_reachable G v').mp (hmark v' hv')
  intro hr
  have haa : P (some a) :=
    (torusUnmarked_iff_not_ghost_reachable G a).mp (hmark a p.start_mem_support)
  exact (reachable_preserves P hstep hr haa) Reachable.rfl

private theorem pathEdges_disjoint {V : Type*} {G H : SimpleGraph V} {a b : V}
    (p : H.Walk a b)
    (hsep : ∀ u ∈ p.support, ∀ v ∈ p.support, G.Reachable u v → u = v) :
    Disjoint G.edgeSet p.edgeSet := by
  apply Set.disjoint_left.2
  intro e
  induction e using Sym2.ind with
  | h u v =>
    intro hG hp
    have he := (SimpleGraph.mem_edgeSet G).1 hG
    exact he.ne (hsep u (p.fst_mem_support_of_mem_edges hp)
      v (p.snd_mem_support_of_mem_edges hp) he.reachable)

private theorem pathEdgeSet_card {V : Type*} {H : SimpleGraph V} {a b : V}
    {p : H.Walk a b} (hp : p.IsPath) : p.edgeSet.ncard = p.length := by
  classical
  have heq : ↑p.edges.toFinset = p.edgeSet := by ext; simp
  rw [← heq, Set.ncard_coe_Finset, List.toFinset_card_of_nodup hp.edges_nodup,
    Walk.length_edges]

private theorem pathEdgeSet_fromEdgeSet {V : Type*} {H : SimpleGraph V}
    {a b : V} (p : H.Walk a b) : (fromEdgeSet p.edgeSet).edgeSet = p.edgeSet := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_self_iff_disjoint' ]
  exact Set.disjoint_left.2 fun e h hd =>
    not_isDiag_of_mem_edgeSet H (p.edges_subset_edgeSet h) hd

private theorem insertTorusPath_weight {d n : ℕ} {scale : TorusScale}
    {a b : TorusSite scale d n} (G : SimpleGraph (Option (TorusSite scale d n)))
    (p : (torusGraph scale d n).Walk a b) (hp : p.IsPath)
    (hG : G ≤ markedTorusGraph scale d n) (hacyclic : G.IsAcyclic)
    (hmark : ∀ u ∈ p.support, torusUnmarked G u)
    (hsep : ∀ u ∈ p.support, ∀ v ∈ p.support, (torusBulk G).Reachable u v → u = v)
    (β h : ℝ) (hβ : 0 ≤ β) :
    torusForestWeight scale d n β h (insertTorusPath G p) =
      β ^ p.length * torusForestWeight scale d n β h G := by
  classical
  obtain ⟨hh, ha, _⟩ := insertTorusPath_spec G p hp hG hacyclic hmark hsep
  have hedge : (torusBulk (insertTorusPath G p)).edgeSet.ncard =
      (torusBulk G).edgeSet.ncard + p.length := by
    rw [insertTorusPath_bulk, edgeSet_sup, pathEdgeSet_fromEdgeSet,
      Set.ncard_union_eq (pathEdges_disjoint p hsep), pathEdgeSet_card hp]
  have hghost :
      (Finset.univ.filter fun a => (insertTorusPath G p).Adj (some a) none) =
      (Finset.univ.filter fun a => G.Adj (some a) none) := by
    ext u
    simp [insertTorusPath_ghost]
  simp only [torusForestWeight, hG, hacyclic, hh, ha, and_self, if_true, max_eq_right hβ,
    hedge, hghost, pow_add]
  ring

private theorem insertTorusPath_recover {d n : ℕ} {scale : TorusScale}
    {a b : TorusSite scale d n} (G : SimpleGraph (Option (TorusSite scale d n)))
    (p : (torusGraph scale d n).Walk a b)
    (hmark : ∀ u ∈ p.support, torusUnmarked G u)
    (hsep : ∀ u ∈ p.support, ∀ v ∈ p.support, (torusBulk G).Reachable u v → u = v) :
    (insertTorusPath G p).deleteEdges (enlargeTorusPath p).edgeSet = G := by
  have hsupp := enlargeTorusPath_support p
  have hsep' : ∀ u ∈ (enlargeTorusPath p).support, ∀ v ∈ (enlargeTorusPath p).support,
      G.Reachable u v → u = v := by
    intro u hu v hv hr
    rw [hsupp] at hu hv
    obtain ⟨u', hu', heqU⟩ := List.mem_map.mp hu
    obtain ⟨v', hv', heqV⟩ := List.mem_map.mp hv
    subst u
    subst v
    exact congrArg some (hsep u' hu' v' hv'
      ((some_reachable_iff_bulk_of_unmarked (hmark u' hu')).mp hr))
  apply edgeSet_inj.mp
  rw [edgeSet_deleteEdges, insertTorusPath, edgeSet_sup, pathEdgeSet_fromEdgeSet]
  have hd : Disjoint G.edgeSet (enlargeTorusPath p).edgeSet := pathEdges_disjoint _ hsep'
  exact Set.union_diff_cancel_right (Set.disjoint_iff_inter_eq_empty.mp hd).le

private def torusPathPattern {d n : ℕ} (scale : TorusScale)
    (S : Finset (Lattice d)) (G : SimpleGraph (Option (TorusSite scale d n))) : Prop :=
  (G ≤ markedTorusGraph scale d n ∧ G.IsAcyclic) ∧
    (∀ a ∈ S, torusUnmarked G (torusSite scale n a)) ∧
    ∀ a ∈ S, ∀ b ∈ S, (torusBulk G).Reachable (torusSite scale n a) (torusSite scale n b) → a = b

private theorem periodicPattern_valid {d n : ℕ} (scale : TorusScale) (β h : ℝ)
    (S : Finset (Lattice d)) :
    periodicPattern scale d β h n S =
      torusProbability scale d n β h (torusPathPattern scale S) := by
  classical
  unfold periodicPattern torusProbability torusPathPattern
  congr 1
  symm
  apply Finset.sum_subset
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
    exact hG.2
  · intro G hG hbad
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG hbad
    have hn : ¬ (G ≤ markedTorusGraph scale d n ∧ G.IsAcyclic) :=
      fun h => hbad ⟨h, hG⟩
    simp [torusForestWeight, hn]

set_option maxHeartbeats 400000 in
/-- A fixed finite list of prescribed paths contributes at most the
unmarked two-point probability on every torus that embeds their sites. -/
theorem periodicPattern_pathList_bound {d n : ℕ} (scale : TorusScale) (β h : ℝ)
    (hβ : 0 ≤ β) {a b : Lattice d} (s : Finset (LatticePath d a b))
    (hinj : Set.InjOn (torusSite scale n)
      (↑(s.biUnion pathSites) : Set (Lattice d))) :
    (∑ γ ∈ s, pathWeight β γ * periodicPattern scale d β h n (pathSites γ)) ≤
      periodicTwoPoint scale d β h n (b - a) := by
  classical
  let Ω := SimpleGraph (Option (TorusSite scale d n))
  let p (γ : LatticePath d a b) := γ.1.map (torusSiteHom scale d n)
  let valid (γ : LatticePath d a b) : Ω → Prop := torusPathPattern scale (pathSites γ)
  let source := s.sigma (fun γ => (Finset.univ : Finset Ω).filter (valid γ))
  let add := fun q : Sigma (fun _ : LatticePath d a b => Ω) => insertTorusPath q.2 (p q.1)
  let goal : Finset Ω := Finset.univ.filter (fun G =>
    (torusBulk G).Reachable (torusSite scale n a) (torusSite scale n b) ∧
      torusUnmarked G (torusSite scale n a))
  have hinjOne (γ : LatticePath d a b) (hγ : γ ∈ s) :
      Set.InjOn (torusSite scale n) (↑(pathSites γ) : Set (Lattice d)) :=
    hinj.mono (fun x hx => Finset.mem_biUnion.2 ⟨γ, hγ, hx⟩)
  have hp (γ : LatticePath d a b) (hγ : γ ∈ s) : (p γ).IsPath :=
    torusPath_isPath scale n γ (hinjOne γ hγ)
  have data (γ : LatticePath d a b) (G : Ω) (hv : valid γ G) :
      (∀ x ∈ (p γ).support, torusUnmarked G x) ∧
      ∀ x ∈ (p γ).support, ∀ y ∈ (p γ).support, (torusBulk G).Reachable x y → x = y := by
    have supp : (p γ).support = γ.1.support.map (torusSite scale n) := Walk.support_map _ _
    constructor
    · intro x hx
      rw [supp] at hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact hv.2.1 u (by simpa [pathSites] using hu)
    · intro x hx y hy hxy
      rw [supp] at hx hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hy
      exact congrArg (torusSite scale n)
        (hv.2.2 u (by simpa [pathSites] using hu) v (by simpa [pathSites] using hv') hxy)
  have valid_mem {q : Sigma (fun _ : LatticePath d a b => Ω)} (hq : q ∈ source) :
      q.1 ∈ s ∧ valid q.1 q.2 := by simpa [source] using hq
  have injective : Set.InjOn add (↑source : Set (Sigma (fun _ : LatticePath d a b => Ω))) := by
    rintro ⟨γ, G⟩ hx ⟨η, H⟩ hy heq
    obtain ⟨hγ, hv⟩ := valid_mem hx
    obtain ⟨hη, hw⟩ := valid_mem hy
    have hac := (insertTorusPath_spec G (p γ) (hp γ hγ) hv.1.1 hv.1.2
      (data γ G hv).1 (data γ G hv).2).2.1
    have hcontain (q : (torusGraph scale d n).Walk (torusSite scale n a) (torusSite scale n b))
        (H : Ω) : ∀ e ∈ (enlargeTorusPath q).edges, e ∈ (insertTorusPath H q).edgeSet := by
      intro e h
      rw [insertTorusPath, edgeSet_sup, pathEdgeSet_fromEdgeSet]
      exact Or.inr h
    have hleft := hcontain (p γ) G
    have hright : ∀ e ∈ (enlargeTorusPath (p η)).edges, e ∈ (insertTorusPath G (p γ)).edgeSet :=
      fun e he => by
        change e ∈ (add ⟨γ, G⟩).edgeSet
        rw [heq]
        exact hcontain (p η) H e he
    have heqPath := hac.path_unique
      ⟨(enlargeTorusPath (p γ)).transfer _ hleft,
        (enlargeTorusPath_isPath (hp γ hγ)).transfer hleft⟩
      ⟨(enlargeTorusPath (p η)).transfer _ hright,
        (enlargeTorusPath_isPath (hp η hη)).transfer hright⟩
    have hLift := congrArg Subtype.val heqPath
    have hep : p γ = p η := by
      apply (Walk.map_injective_of_injective
        (f := torusBulkEmbedding scale d n) (Option.some_injective _) _ _)
      apply walk_support_injective
      simpa only [Walk.support_transfer] using congrArg Walk.support hLift
    have hγη := torusPath_eq_of_map_eq scale n γ η
      (hinj.mono (by
        intro u hu
        rcases Finset.mem_union.mp hu with h | h
        · exact Finset.mem_biUnion.2 ⟨γ, hγ, h⟩
        · exact Finset.mem_biUnion.2 ⟨η, hη, h⟩)) hep
    subst η
    have hGH : G = H := by
      rw [← insertTorusPath_recover G (p γ) (data γ G hv).1 (data γ G hv).2,
        ← insertTorusPath_recover H (p γ) (data γ H hw).1 (data γ H hw).2]
      exact congrArg (fun X => X.deleteEdges (enlargeTorusPath (p γ)).edgeSet) heq
    subst H
    rfl
  have hInto : source.image add ⊆ goal := by
    intro z hz
    obtain ⟨⟨γ, G⟩, hγG, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hγ, hg⟩ := valid_mem hγG
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · change (torusBulk (insertTorusPath G (p γ))).Reachable _ _
      rw [insertTorusPath_bulk]
      exact reachable_after_inserting_path (p γ)
    · exact (insertTorusPath_spec G (p γ) (hp γ hγ) hg.1.1 hg.1.2
        (data γ G hg).1 (data γ G hg).2).2.2
  let w := torusForestWeight scale d n β h
  have hw (q : Sigma (fun _ : LatticePath d a b => Ω)) (hq : q ∈ source) :
      w (add q) = pathWeight β q.1 * w q.2 := by
    obtain ⟨hγ, hg⟩ := valid_mem hq
    simpa only [w, add, pathWeight, p, Walk.length_map] using
      insertTorusPath_weight q.2 (p q.1) (hp q.1 hγ) hg.1.1 hg.1.2
        (data q.1 q.2 hg).1 (data q.1 q.2 hg).2 β h hβ
  have hweightedSum :
      (∑ γ ∈ s, ∑ G ∈ Finset.univ.filter (valid γ), pathWeight β γ * w G) ≤
        ∑ G ∈ goal, w G := by
    rw [Finset.sum_sigma']
    calc
      _ = ∑ q ∈ source, w (add q) := Finset.sum_congr rfl (fun q hq => (hw q hq).symm)
      _ = ∑ G ∈ source.image add, w G := (Finset.sum_image injective).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hInto
        (fun G _ _ => torusForestWeight_nonneg scale d n β h G)
  let Z := torusPartition scale d n β h
  have hfactor (γ : LatticePath d a b) :
      pathWeight β γ * periodicPattern scale d β h n (pathSites γ) =
        (∑ G ∈ Finset.univ.filter (valid γ), pathWeight β γ * w G) / Z := by
    rw [periodicPattern_valid, torusProbability, ← mul_div_assoc, Finset.mul_sum]
  rw [← torusTwoPoint_translate scale d β h n a b, torusProbability]
  simp only [hfactor, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (torusPartition_pos scale d n β h).le
  refine hweightedSum.trans_eq ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext G
  simp [goal]

/-- The finite-list hypothesis of the periodic path argument follows from
eventual injectivity of the lattice projection. -/
theorem periodicPattern_pathList_eventually {d : ℕ} (scale : TorusScale)
    (β : ℝ) (hβ : 0 ≤ β) (a b : Lattice d) (s : Finset (LatticePath d a b)) (h : ℝ) :
    ∃ N, ∀ n ≥ N,
      (∑ γ ∈ s, pathWeight β γ * periodicPattern scale d β h n (pathSites γ)) ≤
        periodicTwoPoint scale d β h n (b - a) := by
  obtain ⟨N, hN⟩ := torusSite_injOn_eventually scale (s.biUnion pathSites)
  exact ⟨N, fun n hn => periodicPattern_pathList_bound scale β h hβ s (hN n hn)⟩

end ArborealGas
