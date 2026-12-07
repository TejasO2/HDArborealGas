import ArborealGas.BoundaryPinModel
import ArborealGas.LabelledContraction
import ArborealGas.BoundaryPinWeights

/-!
# The common configuration law after boundary pinning

Contract the one forced ghost edge for each boundary class. The bulk labels
and the unforced mark labels are retained. Their endpoints in the contracted
quotient agree, after an injective relabelling of the endpoints in use, with
those of the common box-and-torus core.
-/

namespace ArborealGas

open Classical Set
open scoped BigOperators Sym2

variable {d m : ℕ} {W : Type*} {cls : Lattice d → W}

private theorem collapse_boxBoundary_class (hSep : ∀ a ∈ boxInterior d m, ∀ b, cls a = cls b → a = b)
    {a : Lattice d} (ha : a ∈ boxSites d m) :
    collapseVertices none (boxBoundaryVertices m cls) (some (cls a)) =
      Option.map cls (boxCollapse d m a) := by
  by_cases hInterior : a ∈ boxInterior d m
  · have hn : some (cls a) ∉ boxBoundaryVertices m cls := by
      intro h
      obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp h
      have hab := hSep a hInterior b (Option.some.inj heq).symm
      subst b
      exact (Finset.mem_sdiff.mp hb).2 hInterior
    simp [collapseVertices, boxCollapse, hn, hInterior]
  · have hBoundary : a ∈ boxBoundary d m := Finset.mem_sdiff.mpr ⟨ha, hInterior⟩
    have hm : some (cls a) ∈ boxBoundaryVertices m cls := Finset.mem_image.mpr ⟨a, hBoundary, rfl⟩
    simp [collapseVertices, boxCollapse, hm, hInterior]

private theorem boxCollapse_some_mem_interior {a b : Lattice d}
    (h : boxCollapse d m a = some b) : b ∈ boxInterior d m := by
  by_cases ha : a ∈ boxInterior d m
  · have hab : a = b := Option.some.inj (by simpa [boxCollapse, ha] using h)
    exact hab ▸ ha
  · simp [boxCollapse, ha] at h

private theorem labelledVertices_boxCore_mem_interior {A : Set (BoxGhostLabel d)}
    {x : Lattice d} (hx : some x ∈ labelledVertices (boxCoreEndpoint m) A) :
    x ∈ boxInterior d m := by
  obtain ⟨e, _, y, h⟩ := hx
  cases e with
  | inl e =>
    induction e using Sym2.ind with
    | _ a b =>
      change s(boxCollapse d m a,boxCollapse d m b) = s(some x,y) at h
      rcases Sym2.eq_iff.mp h with h | h
      · exact boxCollapse_some_mem_interior h.1
      · exact boxCollapse_some_mem_interior h.2
  | inr a =>
    change s(none,boxCollapse d m a) = s(some x,y) at h
    rcases Sym2.eq_iff.mp h with h | h
    · cases h.1
    · exact boxCollapse_some_mem_interior h.2

private theorem boxCore_optionMap_injOn {A : Set (BoxGhostLabel d)}
    (hSep : ∀ a ∈ boxInterior d m, ∀ b, cls a = cls b → a = b) :
    (labelledVertices (boxCoreEndpoint m) A).InjOn (Option.map cls) := by
  intro u hu v hv heq
  cases u with
  | none => cases v <;> simp_all
  | some a =>
    cases v with
    | none => simp at heq
    | some b =>
      have hab : cls a = cls b := Option.some.inj heq
      exact congrArg some (hSep a (labelledVertices_boxCore_mem_interior hu) b hab)

private theorem collapse_boxGhostEndpoint {bulk : Finset (Sym2 (Lattice d))}
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (hSep : ∀ a ∈ boxInterior d m, ∀ b, cls a = cls b → a = b)
    {e : BoxGhostLabel d} (he : e ∈ boxGhostCandidates bulk m) :
    (boxGhostEndpoint cls e).map (collapseVertices none (boxBoundaryVertices m cls)) =
      (boxCoreEndpoint m e).map (Option.map cls) := by
  cases e with
  | inl e =>
    have hb := (bulk_mem_boxGhostCandidates e).mp he
    induction e using Sym2.ind with
    | _ a b =>
      change s(collapseVertices none (boxBoundaryVertices m cls) (some (cls a)),
        collapseVertices none (boxBoundaryVertices m cls) (some (cls b))) =
        s(Option.map cls (boxCollapse d m a),Option.map cls (boxCollapse d m b))
      rw [collapse_boxBoundary_class hSep (hbulk _ hb _ (Sym2.mem_mk_left a b)),
        collapse_boxBoundary_class hSep (hbulk _ hb _ (Sym2.mem_mk_right a b))]
  | inr a =>
    have ha := (mark_mem_boxGhostCandidates a).mp he
    change s(collapseVertices none (boxBoundaryVertices m cls) none,
      collapseVertices none (boxBoundaryVertices m cls) (some (cls a))) =
      s(none,Option.map cls (boxCollapse d m a))
    rw [collapseVertices_root, collapse_boxBoundary_class hSep ha]

/-- With all boundary pins forced, a subset of the free labels is admissible
exactly when it uses only core labels and is a labelled forest on the core. -/
theorem boxPins_compatible {bulk : Finset (Sym2 (Lattice d))}
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (hSep : ∀ a ∈ boxInterior d m, ∀ b, cls a = cls b → a = b)
    (A : Finset (BoxGhostLabel d)) (hA : A ⊆ boxGhostCandidates bulk m \ boxPinLabels m cls) :
    labelledForest (boxGhostEndpoint cls) (↑(boxPinLabels m cls ∪ A) : Set (BoxGhostLabel d)) ↔
      A ⊆ boxGhostCore bulk m ∧ labelledForest (boxCoreEndpoint m) (↑A : Set (BoxGhostLabel d)) := by
  let P := boxPinLabels m cls
  let S := boxBoundaryVertices m cls
  let pin := boxPinLabel m cls
  have hP : (↑P : Set (BoxGhostLabel d)) = pin '' (↑S : Set (Option W)) := by
    exact Finset.coe_image
  have hApart : ∀ e ∈ A, e ∉ P := fun _ he => (Finset.mem_sdiff.mp (hA he)).2
  have hRest : (↑(P ∪ A) : Set (BoxGhostLabel d)) \ pin '' (↑S : Set (Option W)) = ↑A := by
    rw [← hP]
    ext e
    simp only [Finset.coe_union, Set.mem_diff, Set.mem_union, Finset.mem_coe]
    exact ⟨fun h => h.1.resolve_left h.2, fun he => ⟨Or.inr he, hApart e he⟩⟩
  have hPinMem (v : Option W) (hv : v ∈ S) : pin v ∈ (↑(P ∪ A) : Set (BoxGhostLabel d)) :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  have hPinEnd (v : Option W) (hv : v ∈ S) : boxGhostEndpoint cls (pin v) = s(none,v) := by
    obtain ⟨a, _, hp, hv'⟩ := boxPinLabel_spec hv
    change boxGhostEndpoint cls (boxPinLabel m cls v) = s(none,v)
    rw [hp]
    change s(none,some (cls a)) = s(none,v)
    rw [hv']
  have hContract := labelledForest_contract_star_iff (boxGhostEndpoint cls)
    (↑(P ∪ A) : Set (BoxGhostLabel d)) none S pin (none_not_mem_boxBoundaryVertices m cls)
    hPinMem hPinEnd
  rw [hRest] at hContract
  have hRename := labelledForest_map_iff_of_injOn (boxCoreEndpoint m) (↑A : Set (BoxGhostLabel d))
    (Option.map cls) (boxCore_optionMap_injOn hSep)
  have hMap := labelledForest_congrOn (A := (↑A : Set (BoxGhostLabel d)))
    (fun e he => collapse_boxGhostEndpoint hbulk hSep ((Finset.mem_sdiff.mp (hA he)).1))
  rw [← hContract, hMap, hRename]
  constructor
  · intro h
    refine ⟨?_, h⟩
    intro e he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hA he)).1, h.1 e he⟩
  · exact And.right

/-- The normalized law after forcing the pins has the core's weights and
feasibility predicate on the remaining edge labels. -/
theorem pinnedBoxProductMean_eq_core {bulk : Finset (Sym2 (Lattice d))}
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (hSep : ∀ a ∈ boxInterior d m, ∀ b, cls a = cls b → a = b)
    (w : BoxGhostLabel d → ℝ) (hW : ∀ e ∈ boxPinLabels m cls, w e ≠ 0)
    (f : Finset (BoxGhostLabel d) → ℝ) :
    pinnedProductSum (fun A => labelledForest (boxGhostEndpoint cls) (↑A : Set (BoxGhostLabel d)))
        w (boxGhostCandidates bulk m) (boxPinLabels m cls) f /
      pinnedProductSum (fun A => labelledForest (boxGhostEndpoint cls) (↑A : Set (BoxGhostLabel d)))
        w (boxGhostCandidates bulk m) (boxPinLabels m cls) (fun _ => 1) =
      (∑ A ∈ (boxGhostCore bulk m).powerset,
        labelledProductWeight (fun B => labelledForest (boxCoreEndpoint m) (↑B : Set (BoxGhostLabel d)))
          w A * f A) /
        hereditaryPartition (fun B => labelledForest (boxCoreEndpoint m) (↑B : Set (BoxGhostLabel d)))
          w (boxGhostCore bulk m) := by
  apply pinnedProductMean_eq_core _ _ _ _ _ _ (boxPinLabels_subset_candidates cls bulk) _
    (boxPins_compatible hbulk hSep) hW
  intro e he
  exact Finset.mem_sdiff.mpr ⟨boxGhostCore_subset_candidates bulk he,
    fun hp => Finset.disjoint_left.mp (boxPinLabels_disjoint_core cls bulk) hp he⟩

end ArborealGas
