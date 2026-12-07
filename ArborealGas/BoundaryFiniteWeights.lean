import ArborealGas.BoundaryGeneratingPolynomial
import ArborealGas.FiniteLabelledQuotient
import ArborealGas.MarkedForest

/-!
# Effective weights in the finite marked box

Each bulk edge keeps its real effective weight. Each ghost edge gets
the field-weighted sum of the generating variables of its original
site labels.
-/

namespace ArborealGas

open SimpleGraph
open scoped Sym2 BigOperators

section Split

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommMonoid R]

noncomputable local instance (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

omit [Fintype V] [DecidableEq V] in
private theorem ghostPair_inj : Function.Injective (fun a : V => s((none : Option V), some a)) := by
  intro a b h
  simpa [Sym2.eq_iff] using h

omit [Fintype V] [DecidableEq V] in
private theorem bulkPair_ne_ghostPair (e : Sym2 V) (a : V) :
    e.map some ≠ s(none, some a) := by
  induction e using Sym2.ind with
  | _ x y => simp [Sym2.eq_iff]

private theorem split_ghost_edgeFinset (G : SimpleGraph (Option V)) :
    G.edgeFinset = (torusBulk G).edgeFinset.image (Sym2.map some) ∪
      (ghostMarks G).image (fun a => s(none, some a)) := by
  classical
  ext e
  constructor
  · intro he
    induction e using Sym2.ind with
    | _ a b =>
      have hab := (SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp he)
      cases a with
      | none =>
        cases b with
        | none => exact (G.loopless _ hab).elim
        | some b =>
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (mem_ghostMarks.mpr hab.symm))
      | some a =>
        cases b with
        | none =>
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a, mem_ghostMarks.mpr hab, Sym2.eq_swap⟩)
        | some b =>
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(a,b),
            SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hab), rfl⟩)
  · intro he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · obtain ⟨eb, hb, rfl⟩ := Finset.mem_image.mp he
      induction eb using Sym2.ind with
      | _ a b =>
        exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr
          ((SimpleGraph.mem_edgeSet (torusBulk G)).mp (SimpleGraph.mem_edgeFinset.mp hb)))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr
        (mem_ghostMarks.mp ha).symm)

/-- Separate the weighted product on a ghost graph into its bulk and
ghost-edge factors. -/
theorem prod_ghost_edgeFinset (G : SimpleGraph (Option V)) (w : Sym2 (Option V) → R) :
    (∏ e ∈ G.edgeFinset, w e) =
      (∏ e ∈ (torusBulk G).edgeFinset, w (e.map some)) *
        (∏ a ∈ ghostMarks G, w s(none, some a)) := by
  classical
  rw [split_ghost_edgeFinset, Finset.prod_union, Finset.prod_image, Finset.prod_image]
  · exact ghostPair_inj.injOn
  · exact (Sym2.map.injective (Option.some_injective V)).injOn
  · rw [Finset.disjoint_left]
    intro e he hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hg
    exact bulkPair_ne_ghostPair a b heq.symm

end Split

section Box

variable {d : ℕ} {W : Type*} [DecidableEq W]

/-- The quotient class of one original boxed site. -/
def boxClassOfSite {m : ℕ} (cls : Lattice d → W) (a : BoxSite d m) :
    ↥(boxQuotientClasses m cls) :=
  ⟨cls a.val, Finset.mem_image_of_mem _ a.property⟩

/-- The finite simple host graph records every nonloop candidate pair. -/
def finiteBoxGhostHost (m : ℕ) (cls : Lattice d → W) (bulk : Finset (Sym2 (Lattice d))) :
    SimpleGraph (Option (↥(boxQuotientClasses m cls))) :=
  labelledGraph (finiteBoxGhostEndpoint m cls) (↑(boxGhostCandidates bulk m) : Set _)

theorem boxClassOfSite_surjective {m : ℕ} (cls : Lattice d → W) :
    Function.Surjective (boxClassOfSite (m := m) cls) := by
  intro v
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp v.property
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

/-- Every bulk vertex has a ghost edge in the original candidate host. -/
theorem finiteBoxGhostHost_eq_setGhostMarks (m : ℕ) (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) :
    finiteBoxGhostHost m cls bulk =
      setGhostMarks (torusBulk (finiteBoxGhostHost m cls bulk)) Finset.univ := by
  classical
  have he : ghostMarks (finiteBoxGhostHost m cls bulk) = Finset.univ := by
    ext a
    simp only [mem_ghostMarks, Finset.mem_univ, iff_true]
    obtain ⟨l, hl, he⟩ := finiteBoxGhostEndpoint_ghost_candidate cls bulk a
    apply SimpleGraph.Adj.symm
    exact SimpleGraph.fromEdgeSet_adj _ |>.mpr ⟨⟨l, hl, he⟩, by simp⟩
  rw [← he, setGhostMarks_bulk_marks]

theorem le_finiteBoxGhostHost_iff {m : ℕ} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (G : SimpleGraph (Option (↥(boxQuotientClasses m cls)))) :
    G ≤ finiteBoxGhostHost m cls bulk ↔ torusBulk G ≤ torusBulk (finiteBoxGhostHost m cls bulk) := by
  constructor
  · exact fun h _ _ hab => h hab
  · intro h a b hab
    rw [finiteBoxGhostHost_eq_setGhostMarks]
    cases a <;> cases b
    · exact (G.loopless _ hab).elim
    · exact Finset.mem_univ _
    · exact Finset.mem_univ _
    · exact h hab

/-- Effective real bulk weight for a simple edge in the finite quotient. -/
def finiteBoxBulkWeight (m : ℕ) (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ)
    (e : Sym2 (↥(boxQuotientClasses m cls))) : ℝ :=
  parallelEdgeWeight (boxGhostCandidates bulk m) (finiteBoxGhostEndpoint m cls) w (e.map some)

/-- The effective weights on surviving bulk pairs are strictly positive
whenever the original labels have positive weight. -/
theorem finiteBoxBulkWeight_pos {m : ℕ} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ)
    (hw : ∀ l ∈ boxGhostCandidates bulk m, 0 < w l)
    {e : Sym2 (↥(boxQuotientClasses m cls))}
    (he : e ∈ (torusBulk (finiteBoxGhostHost m cls bulk)).edgeSet) :
    0 < finiteBoxBulkWeight m cls bulk w e := by
  classical
  have hE : e.map some ∈ (finiteBoxGhostHost m cls bulk).edgeSet := by
    induction e using Sym2.ind with
    | _ a b =>
      exact (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.mem_edgeSet _).mp he)
  rw [finiteBoxGhostHost, labelledGraph, SimpleGraph.edgeSet_fromEdgeSet] at hE
  obtain ⟨l, hl, hle⟩ := hE.1
  unfold finiteBoxBulkWeight parallelEdgeWeight
  exact Finset.sum_pos (fun q hq => hw q (Finset.mem_filter.mp hq).1)
    ⟨l, Finset.mem_filter.mpr ⟨hl, hle⟩⟩

/-- The variables multiply only original ghost labels. The effective
weight of each bulk pair is therefore independent of the variables. -/
theorem finiteBoxBulkWeight_complex {m : ℕ} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) (z : BoxSite d m → ℂ)
    (e : Sym2 (↥(boxQuotientClasses m cls))) :
    parallelEdgeWeight (boxGhostCandidates bulk m) (finiteBoxGhostEndpoint m cls)
      (fun l => (w l : ℂ) * boxLabelArgument z l) (e.map some) =
      (finiteBoxBulkWeight m cls bulk w e : ℂ) := by
  classical
  unfold finiteBoxBulkWeight parallelEdgeWeight
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  cases l with
  | inl l => simp [boxLabelArgument]
  | inr a =>
    have ha := (mark_mem_boxGhostCandidates a).mp (Finset.mem_filter.mp hl).1
    have hc : cls a ∈ boxQuotientClasses m cls := Finset.mem_image_of_mem _ ha
    have he := (Finset.mem_filter.mp hl).2
    change s(restrictGhostVertex _ none, restrictGhostVertex _ (some (cls a))) = e.map some at he
    rw [restrictGhostVertex_none, restrictGhostVertex_some hc] at he
    exact (bulkPair_ne_ghostPair _ _ he.symm).elim

/-- The effective ghost-edge weight is the weighted linear form in the
variables of the original site labels belonging to that class. -/
theorem finiteBoxGhostWeight_complex {m : ℕ} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d)))
    (hb : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (w : BoxGhostLabel d → ℝ) (z : BoxSite d m → ℂ)
    (v : ↥(boxQuotientClasses m cls)) :
    parallelEdgeWeight (boxGhostCandidates bulk m) (finiteBoxGhostEndpoint m cls)
      (fun l => (w l : ℂ) * boxLabelArgument z l) s(none, some v) =
      ∑ a ∈ Finset.univ.filter (fun a : BoxSite d m => boxClassOfSite cls a = v),
        (w (Sum.inr a.val) : ℂ) * z a := by
  classical
  unfold parallelEdgeWeight
  symm
  refine Finset.sum_bij (fun (a : BoxSite d m) _ => Sum.inr a.val) ?_ ?_ ?_ ?_
  · intro a ha
    have he : Sum.inr a.val ∈ boxGhostCandidates bulk m :=
      (mark_mem_boxGhostCandidates a.val).mpr a.property
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    apply (finiteBoxGhostEndpoint_eq_ghost_iff hb he v).mpr
    exact ⟨a.val, rfl, congrArg Subtype.val (Finset.mem_filter.mp ha).2⟩
  · intro a _ b _ he
    exact Subtype.ext (Sum.inr.inj he)
  · intro l hl
    obtain ⟨hL, hv⟩ := Finset.mem_filter.mp hl
    obtain ⟨a, rfl, he⟩ := (finiteBoxGhostEndpoint_eq_ghost_iff hb hL v).mp hv
    have ha := (mark_mem_boxGhostCandidates a).mp hL
    exact ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext he⟩, rfl⟩
  · intro a _
    simp [boxLabelArgument, a.property]

end Box

end ArborealGas
