import ArborealGas.BooleanCylinders
import ArborealGas.CutProof
import ArborealGas.GibbsIntegration
import ArborealGas.LabelledContraction
import ArborealGas.LatticePath

/-!
# Finite patterns determine sealed edge configurations

Deleting an occupied edge from a tested finite tree detaches a new test site.
Iterating this identity gives all-open probabilities, and hence isolation.
The same finite-volume odds then insert an arbitrary forest on the isolated sites.
-/

namespace ArborealGas

open Classical MeasureTheory Set SimpleGraph
open scoped ENNReal Sym2

/-- The finite set of lattice edges with at least one endpoint in `S`. -/
noncomputable def incidentEdges {d : ℕ} (S : Finset (Lattice d)) : Finset (Sym2 (Lattice d)) :=
  S.biUnion fun a => Finset.univ.image fun p : Fin d × Bool => s(a, a + directedStep p)

theorem mem_incidentEdges {d : ℕ} {S : Finset (Lattice d)} {a b : Lattice d} :
    s(a,b) ∈ incidentEdges S ↔ nearestNeighbour a b ∧ (a ∈ S ∨ b ∈ S) := by
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    have hNear := (coordinate_neighbour_iff_directedStep x (x + directedStep p)).mpr ⟨p,rfl⟩
    rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hNear,Or.inl hx⟩
    · exact ⟨(latticeGraph d).symm hNear,Or.inr hx⟩
  · rintro ⟨hNear, ha | hb⟩
    · obtain ⟨p,hp⟩ := (coordinate_neighbour_iff_directedStep a b).mp hNear
      exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨p,Finset.mem_univ _, by rw [← hp]⟩⟩
    · obtain ⟨p,hp⟩ := (coordinate_neighbour_iff_directedStep b a).mp ((latticeGraph d).symm hNear)
      exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_image.mpr ⟨p,Finset.mem_univ _, by rw [← hp, Sym2.eq_swap]⟩⟩

theorem incidentEdges_isLatticeEdge {d : ℕ} (S : Finset (Lattice d)) :
    ∀ e ∈ incidentEdges S, IsLatticeEdge e := by
  intro e
  induction e using Sym2.ind with
  | _ a b => exact fun h => ⟨a,b,rfl,(mem_incidentEdges.mp h).1⟩

theorem incidentEdges_mono {d : ℕ} {S T : Finset (Lattice d)} (h : S ⊆ T) :
    incidentEdges S ⊆ incidentEdges T := by
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    rintro he
    obtain ⟨hn, hs⟩ := mem_incidentEdges.mp he
    exact mem_incidentEdges.mpr ⟨hn,hs.imp (fun ha => h ha) (fun hb => h hb)⟩

@[simp] theorem incidentEdges_empty {d : ℕ} : incidentEdges (∅ : Finset (Lattice d)) = ∅ := by
  simp [incidentEdges]

theorem incidentEdges_union {d : ℕ} (S T : Finset (Lattice d)) :
    incidentEdges (S ∪ T) = incidentEdges S ∪ incidentEdges T := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_incidentEdges, Finset.mem_union]
    tauto

private def containsEdges {d : ℕ} (F : Finset (Sym2 (Lattice d))) : Set (Configuration d) :=
  {ω | (↑F : Set (Sym2 (Lattice d))) ⊆ ω.edgeSet}

private theorem measurableSet_containsEdges {d : ℕ} (F : Finset (Sym2 (Lattice d))) :
    MeasurableSet (containsEdges F) := by
  have he : containsEdges F = ⋂ e : F, {ω | e.val ∈ ω.edgeSet} := by
    ext ω
    simp [containsEdges, Set.subset_def]
  rw [he]
  exact MeasurableSet.iInter (fun e : F => measurableSet_edgeOccupancy e.val)

private theorem exterior_mem_containsEdges_iff {d : ℕ} {ω : Configuration d} {a b : Lattice d}
    {F : Finset (Sym2 (Lattice d))} (h : s(a,b) ∉ F) :
    exteriorConfiguration {s(a,b)} ω ∈ containsEdges F ↔ ω ∈ containsEdges F := by
  rw [show exteriorConfiguration {s(a,b)} ω = ω.deleteEdges {s(a,b)} from exterior_singleton ..]
  change (↑F : Set (Sym2 (Lattice d))) ⊆ (ω.deleteEdges {s(a,b)}).edgeSet ↔
    (↑F : Set (Sym2 (Lattice d))) ⊆ ω.edgeSet
  rw [edgeSet_deleteEdges]
  exact ⟨fun hl e he => (hl he).1, fun hr e he => ⟨hr he, fun hEq =>
    h (Set.mem_singleton_iff.mp hEq ▸ he)⟩⟩

/-- Cutting the occupied edge at a tested site separates off the new test site. -/
private theorem separatedFinite_after_edge_cut {d : ℕ} {ω : Configuration d}
    {S : Finset (Lattice d)} {a b : Lattice d} (hω : ω.IsAcyclic)
    (ha : a ∈ S) (hb : b ∉ S) (hab : ω.Adj a b) :
    ω ∈ separatedFinite S ↔ exteriorConfiguration {s(a,b)} ω ∈ separatedFinite (insert b S) := by
  let H := exteriorConfiguration {s(a,b)} ω
  have hDel : H = ω.deleteEdges {s(a,b)} := exterior_singleton ..
  have hLe : @LE.le (SimpleGraph (Lattice d)) _ H ω := by rw [hDel]; exact ω.deleteEdges_le _
  have hBridge : ¬ H.Reachable a b := by rw [hDel]; exact delete_not_reachable hω hab
  have hTree : tree ω a = tree H a ∪ tree H b := by rw [hDel]; exact tree_delete_union hω hab
  have hFinSubset (x : Lattice d) : tree H x ⊆ tree ω x := by
    intro y hy
    exact (mem_tree_iff ω y x).mpr (((mem_tree_iff H y x).mp hy).mono hLe)
  have hInj {x y : Lattice d} (h : H.Reachable x y) : ω.Reachable x y := h.mono hLe
  have hCut {x y : Lattice d} (h : ω.Reachable x y) :
      H.Reachable x y ∨ ω.Reachable x a := by
    obtain ⟨p⟩ := h
    by_cases hp : s(a,b) ∈ p.edges
    · exact Or.inr ⟨p.takeUntil a (p.fst_mem_support_of_mem_edges hp)⟩
    · exact Or.inl (by rw [hDel]; exact delete_reachable_of_not_mem p hp)
  change ω ∈ separatedFinite S ↔ H ∈ separatedFinite (insert b S)
  constructor
  · intro hs
    have hAway (x : Lattice d) (hx : x ∈ S) (hr : H.Reachable x b) : False := by
      have heq : x = a := hs.2 hx ha ((tree_eq_iff_reachable ω x a).mpr
        ((hInj hr).trans hab.symm.reachable))
      exact hBridge (heq ▸ hr)
    refine ⟨?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        apply Set.Finite.subset _ (hFinSubset b)
        rw [← (tree_eq_iff_reachable ω a b).mpr hab.reachable]
        exact hs.1 a ha
      · exact (hs.1 x hx).subset (hFinSubset x)
    · intro x hx y hy hxy
      have hr := (tree_eq_iff_reachable H x y).mp hxy
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        rcases Finset.mem_insert.mp hy with hy | hy
        · exact hy.symm
        · exact (hAway y hy hr.symm).elim
      · rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          exact (hAway x hx hr).elim
        · exact hs.2 hx hy ((tree_eq_iff_reachable ω _ _).mpr (hInj hr))
  · intro hs
    have ha' : a ∈ insert b S := Finset.mem_insert_of_mem ha
    have hb' : b ∈ insert b S := Finset.mem_insert_self _ _
    have hAway (x : Lattice d) (hx : x ∈ S) (hne : x ≠ a) : ¬ ω.Reachable a x := by
      intro hr
      have hm := (mem_tree_iff ω x a).mpr hr
      rw [hTree] at hm
      rcases hm with hm | hm
      · exact hne (hs.2 (Finset.mem_insert_of_mem hx) ha'
          ((tree_eq_iff_reachable H x a).mpr ((mem_tree_iff H x a).mp hm).symm))
      · exact hb ((hs.2 (Finset.mem_insert_of_mem hx) hb'
          ((tree_eq_iff_reachable H x b).mpr ((mem_tree_iff H x b).mp hm).symm)) ▸ hx)
    refine ⟨?_,?_⟩
    · intro x hx
      by_cases hxa : x = a
      · subst x
        rw [hTree]
        exact (hs.1 a ha').union (hs.1 b hb')
      · apply Set.Finite.subset (hs.1 x (Finset.mem_insert_of_mem hx))
        intro y hy
        exact (mem_tree_iff H y x).mpr
          ((hCut ((mem_tree_iff ω y x).mp hy)).resolve_right (fun hr => hAway x hx hxa hr.symm))
    · intro x hx y hy hxy
      have hr := (tree_eq_iff_reachable ω x y).mp hxy
      by_cases hxa : x = a
      · subst x
        by_cases hya : y = a
        · exact hya.symm
        · exact (hAway y hy hya hr).elim
      · exact hs.2 (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
          ((tree_eq_iff_reachable H x y).mpr
            ((hCut hr).resolve_right (fun hr => hAway x hx hxa hr.symm)))

private theorem IsWiredGibbs.measure_separatedFinite_insert_edge {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ) {S : Finset (Lattice d)}
    {F : Finset (Sym2 (Lattice d))} {a b : Lattice d}
    (ha : a ∈ S) (hb : b ∉ S) (hab : nearestNeighbour a b) (hF : s(a,b) ∉ F) :
    μ (separatedFinite S ∩ containsEdges (insert s(a,b) F)) =
      ENNReal.ofReal β * μ (separatedFinite (insert b S) ∩ containsEdges F) := by
  let A := separatedFinite (insert b S) ∩ containsEdges F
  let ext := exteriorConfiguration {s(a,b)}
  have ha' : a ∈ insert b S := Finset.mem_insert_of_mem ha
  have hb' : b ∈ insert b S := Finset.mem_insert_self _ _
  have hNe : a ≠ b := fun h => hb (h ▸ ha)
  have hA : MeasurableSet A :=
    (measurableSet_separatedFinite _).inter (measurableSet_containsEdges _)
  have hclass : ∀ ω ∈ ext ⁻¹' A,
      wiredExteriorClass {s(a,b)} ω a ≠ wiredExteriorClass {s(a,b)} ω b := by
    intro ω hω he
    have hs : ext ω ∈ separatedFinite (insert b S) := hω.1
    rcases (wiredExteriorClass_eq_iff _ _ _ _).mp he with h | h
    · exact hNe (hs.2 ha' hb' h)
    · exact h.1 (hs.1 a ha')
  have hOpen : (separatedFinite S ∩ containsEdges (insert s(a,b) F) : Set (Configuration d))
      =ᵐ[μ] ((ext ⁻¹' A) ∩ {ω | ω.Adj a b} : Set (Configuration d)) := by
    filter_upwards [hG.2.2.1] with ω hω
    apply propext
    have hIns : ω ∈ containsEdges (insert s(a,b) F) ↔ ω.Adj a b ∧ ω ∈ containsEdges F := by
      simp only [containsEdges, Set.mem_setOf_eq, Finset.coe_insert, Set.insert_subset_iff,
        mem_edgeSet]
    change (ω ∈ separatedFinite S ∧ ω ∈ containsEdges (insert s(a,b) F)) ↔
      (ext ω ∈ A ∧ ω.Adj a b)
    rw [hIns]
    constructor
    · rintro ⟨hs, hab', hF'⟩
      exact ⟨⟨(separatedFinite_after_edge_cut hω.1 ha hb hab').mp hs,
        (exterior_mem_containsEdges_iff hF).mpr hF'⟩,hab'⟩
    · rintro ⟨⟨hs,hF'⟩,hab'⟩
      exact ⟨(separatedFinite_after_edge_cut hω.1 ha hb hab').mpr hs, hab',
        (exterior_mem_containsEdges_iff hF).mp hF'⟩
  have hClosed : (ext ⁻¹' A) ∩ {ω | ¬ω.Adj a b} = A := by
    ext ω
    change (ext ω ∈ A ∧ ¬ω.Adj a b) ↔ ω ∈ A
    constructor
    · rintro ⟨hs,hno⟩
      rwa [show ext ω = ω from exterior_singleton_eq_self hno] at hs
    · intro hs
      have hno : ¬ ω.Adj a b := fun hadj =>
        hNe (hs.1.2 ha' hb' ((tree_eq_iff_reachable ω a b).mpr hadj.reachable))
      exact ⟨by rwa [show ext ω = ω from exterior_singleton_eq_self hno],hno⟩
  rw [measure_congr hOpen, local_odds_singleton hG hab hA hclass, hClosed]

/-- Agreement on `δ` determines all-open tests at edges incident to the tested
finite trees. Each deletion makes one more vertex part of the separation test. -/
private theorem measure_separatedFinite_containsEdges_congr {d : ℕ} {β : ℝ}
    {μ ν : Measure (Configuration d)} (hμ : IsWiredGibbs β μ) (hν : IsWiredGibbs β ν)
    (hδ : δ μ = δ ν) (S : Finset (Lattice d)) (F : Finset (Sym2 (Lattice d)))
    (hF : F ⊆ incidentEdges S) :
    μ (separatedFinite S ∩ containsEdges F) = ν (separatedFinite S ∩ containsEdges F) := by
  letI : IsProbabilityMeasure μ := hμ.2.1
  letI : IsProbabilityMeasure ν := hν.2.1
  induction F using Finset.induction_on generalizing S with
  | empty =>
    have he := congrFun hδ S
    change (μ (separatedFinite S)).toReal = (ν (separatedFinite S)).toReal at he
    rw [containsEdges, Finset.coe_empty]
    simp only [Set.empty_subset, Set.setOf_true, Set.inter_univ]
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal he
  | @insert e F he ih =>
    have hmem : e ∈ incidentEdges S := hF (Finset.mem_insert_self _ _)
    have hsub : F ⊆ incidentEdges S := (Finset.subset_insert _ _).trans hF
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, htouch⟩ := mem_incidentEdges.mp hmem
      have hrec {u v : Lattice d} (hu : u ∈ S) (hv : v ∉ S) (huv : nearestNeighbour u v)
          (hEq : s(u,v) = s(a,b)) :
          μ (separatedFinite S ∩ containsEdges (insert s(a,b) F)) =
            ν (separatedFinite S ∩ containsEdges (insert s(a,b) F)) := by
        have hs : s(u,v) ∉ F := hEq.symm ▸ he
        rw [← hEq, hμ.measure_separatedFinite_insert_edge hu hv huv hs,
          hν.measure_separatedFinite_insert_edge hu hv huv hs,
          ih (insert v S) (hsub.trans (incidentEdges_mono (Finset.subset_insert _ _)))]
      have hzero (ha : a ∈ S) (hb : b ∈ S) :
          separatedFinite S ∩ containsEdges (insert s(a,b) F) = ∅ := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        rintro ω ⟨hsep, hocc⟩
        have hadj := (mem_edgeSet ω).mp (hocc (Finset.mem_insert_self _ _))
        exact hadj.ne (hsep.2 ha hb ((tree_eq_iff_reachable ω a b).mpr hadj.reachable))
      rcases htouch with ha | hb
      · by_cases hb : b ∈ S
        · rw [hzero ha hb, measure_empty, measure_empty]
        · exact hrec ha hb hab rfl
      · by_cases ha : a ∈ S
        · rw [hzero ha hb, measure_empty, measure_empty]
        · exact hrec hb ha ((latticeGraph d).symm hab) Sym2.eq_swap

private theorem separatedFinite_of_isolated {d : ℕ} {S : Finset (Lattice d)}
    {ω : Configuration d} (h : ∀ a ∈ S, ∀ b, ¬ω.Adj a b) : ω ∈ separatedFinite S := by
  have ht (a : Lattice d) (ha : a ∈ S) : tree ω a = {a} := by
    ext b
    rw [mem_tree_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p⟩
      cases p with
      | nil => rfl
      | cons e p => exact (h a ha _ e).elim
    · rintro rfl
      exact Reachable.rfl
  refine ⟨fun a ha => by rw [ht a ha]; exact Set.finite_singleton _, ?_⟩
  intro a ha b hb hEq
  simpa only [ht a ha, ht b hb, Set.singleton_eq_singleton_iff] using hEq

private theorem separatedFinite_of_incident_empty {d : ℕ} {S : Finset (Lattice d)}
    {ω : Configuration d} (hω : IsLatticeForest ω)
    (h : ω ∈ interiorConfigurationEvent (incidentEdges S) ∅) : ω ∈ separatedFinite S := by
  apply separatedFinite_of_isolated
  intro a ha b hab
  have he : s(a,b) ∈ ω.edgeSet ∩ (↑(incidentEdges S) : Set (Sym2 (Lattice d))) :=
    ⟨(mem_edgeSet ω).mpr hab, mem_incidentEdges.mpr ⟨hω.2 hab, Or.inl ha⟩⟩
  change ω.edgeSet ∩ (↑(incidentEdges S) : Set (Sym2 (Lattice d))) =
    ↑(∅ : Finset (Sym2 (Lattice d))) at h
  rw [h] at he
  exact Finset.not_mem_empty _ he

/-- The probability that every edge incident to `S` is closed is determined
by the separated finite-tree probabilities. -/
theorem measure_isolated_sites_congr {d : ℕ} {β : ℝ}
    {μ ν : Measure (Configuration d)} (hμ : IsWiredGibbs β μ) (hν : IsWiredGibbs β ν)
    (hδ : δ μ = δ ν) (S : Finset (Lattice d)) :
    μ (interiorConfigurationEvent (incidentEdges S) ∅) =
      ν (interiorConfigurationEvent (incidentEdges S) ∅) := by
  letI : IsProbabilityMeasure μ := hμ.2.1
  letI : IsProbabilityMeasure ν := hν.2.1
  let E := incidentEdges S
  let test (ω : Configuration d) (e : E) : Bool := decide (e.val ∈ ω.edgeSet)
  have hm : Measurable test := measurable_pi_lambda _ fun e =>
    @measurable_decide_mem _ _ {ω : Configuration d | e.val ∈ ω.edgeSet}
      (fun ω => ω.decidableMemEdgeSet e.val) (measurableSet_edgeOccupancy e.val)
  have hEq : (μ.restrict (separatedFinite S)).map test = (ν.restrict (separatedFinite S)).map test := by
    apply measure_eq_of_trueCylinder
    intro F
    have hpre : test ⁻¹' trueCylinder F = containsEdges (F.image Subtype.val) := by
      ext ω
      simp [test, trueCylinder, containsEdges, Set.subset_def]
    simp only [Measure.map_apply hm (measurableSet_trueCylinder F),hpre,
      Measure.restrict_apply (measurableSet_containsEdges _)]
    simpa only [Set.inter_comm] using measure_separatedFinite_containsEdges_congr hμ hν hδ S _
      (by rintro e he; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he; exact i.property)
  let A := interiorConfigurationEvent E ∅
  have ha : test ⁻¹' {fun _ => false} = A := by
    ext ω
    change test ω = (fun _ => false) ↔ ω ∈ A
    constructor
    · intro h
      change ω.edgeSet ∩ (↑E : Set (Sym2 (Lattice d))) = ↑(∅ : Finset (Sym2 (Lattice d)))
      ext e
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.not_mem_empty, iff_false]
      rintro ⟨he, hE⟩
      have ht := congrFun h ⟨e,hE⟩
      simp [test, he] at ht
    · intro h
      funext e
      have hn : e.val ∉ ω.edgeSet := by
        intro he
        have hBoth : e.val ∈ ω.edgeSet ∩ (↑E : Set (Sym2 (Lattice d))) := ⟨he,e.property⟩
        change ω.edgeSet ∩ (↑E : Set (Sym2 (Lattice d))) = ↑(∅ : Finset (Sym2 (Lattice d))) at h
        rw [h] at hBoth
        exact Finset.not_mem_empty _ hBoth
      simp [test, hn]
  have hf (ρ : Measure (Configuration d)) (hρ : IsWiredGibbs β ρ) :
      (A ∩ separatedFinite S : Set (Configuration d)) =ᵐ[ρ] A := by
    filter_upwards [hρ.2.2.1] with ω hω
    exact propext ⟨And.left, fun h => ⟨h,separatedFinite_of_incident_empty hω h⟩⟩
  have he := congrArg (fun ρ : Measure (E → Bool) => ρ {fun _ => false}) hEq
  change ((μ.restrict (separatedFinite S)).map test) {fun _ => false} =
    ((ν.restrict (separatedFinite S)).map test) {fun _ => false} at he
  rw [Measure.map_apply hm (measurableSet_singleton _),
    Measure.map_apply hm (measurableSet_singleton _), ha,
    Measure.restrict_apply (measurableSet_interiorConfigurationEvent _ _),
    Measure.restrict_apply (measurableSet_interiorConfigurationEvent _ _),
    measure_congr (hf μ hμ), measure_congr (hf ν hν)] at he
  exact he

/-- Once the vertices of a finite set are isolated in the exterior, the
admissible edge patterns supported there are exactly forests. -/
private theorem wiredAdmissible_of_separated {d : ℕ}
    {S : Finset (Lattice d)} {E B : Finset (Sym2 (Lattice d))} {ω : Configuration d}
    (hE : ∀ e ∈ B, IsLatticeEdge e) (hB : ∀ e ∈ B, ∀ a ∈ e, a ∈ S)
    (hForest : (SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d)))).IsAcyclic)
    (h : exteriorConfiguration E ω ∈ separatedFinite S) : wiredAdmissible E B ω := by
  let f := wiredExteriorClass E ω
  have hI : (labelledVertices (id : Sym2 (Lattice d) → _) (↑B : Set _)).InjOn f := by
    rintro a ⟨e, he, a', rfl⟩ b ⟨e', he', b', rfl⟩ hab
    have ha := hB _ he a (Sym2.mem_mk_left a a')
    have hb := hB _ he' b (Sym2.mem_mk_left b b')
    rcases (wiredExteriorClass_eq_iff _ _ _ _).mp hab with heq | hi
    · exact h.2 ha hb heq
    · exact (hi.1 (h.1 a ha)).elim
  change labelledForest (fun e : Sym2 (Lattice d) => e.map f) (↑B : Set _)
  apply (labelledForest_map_iff_of_injOn id (↑B : Set _) f hI).mpr
  refine ⟨?_, Set.injOn_id _, ?_⟩
  · intro e he hdg
    obtain ⟨a,b,rfl,hab⟩ := hE e he
    exact ((latticeGraph d).ne_of_adj hab) (Sym2.mk_isDiag_iff.mp hdg)
  · simpa [labelledGraph] using hForest

/-- For a prescribed forest on `S`, sealing `S` with that forest carries
one factor of `β` per occupied edge relative to isolating all sites of `S`. -/
theorem IsWiredGibbs.measure_sealed_forest {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    (S : Finset (Lattice d)) (B : Finset (Sym2 (Lattice d))) (hB : B ⊆ incidentEdges S)
    (hInside : ∀ e ∈ B, ∀ a ∈ e, a ∈ S)
    (hForest : (SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d)))).IsAcyclic) :
    μ (interiorConfigurationEvent (incidentEdges S) B) =
      ENNReal.ofReal (β ^ B.card) * μ (interiorConfigurationEvent (incidentEdges S) ∅) := by
  let E := incidentEdges S
  let A := exteriorConfiguration E ⁻¹' separatedFinite S
  have hAe : ∀ᵐ ω ∂μ, ω ∈ A := by
    filter_upwards [hG.2.2.1] with ω hω
    apply separatedFinite_of_isolated
    intro a ha b hadj
    obtain ⟨hab, hn⟩ := deleteEdges_adj.mp hadj
    exact hn (mem_incidentEdges.mpr ⟨hω.2 hab, Or.inl ha⟩)
  have hSet (D : Finset (Sym2 (Lattice d))) :
      (A ∩ interiorConfigurationEvent E D : Set (Configuration d)) =ᵐ[μ]
      interiorConfigurationEvent E D := by
    filter_upwards [hAe] with ω hω
    exact propext ⟨And.right, fun h => ⟨hω,h⟩⟩
  have hME : ∀ e ∈ E, IsLatticeEdge e := incidentEdges_isLatticeEdge S
  have hh := hG.local_odds hME hB (Finset.empty_subset E)
    (measurable_exteriorConfiguration E (measurableSet_separatedFinite S))
    (fun ω hω => ⟨wiredAdmissible_of_separated (fun e he => hME e (hB he)) hInside hForest hω,
      wiredAdmissible_empty E ω⟩) (k := B.card) (by simp)
  rw [measure_congr (hSet B), measure_congr (hSet ∅)] at hh
  exact hh

end ArborealGas
