import ArborealGas.BoundaryPinModel
import ArborealGas.LabelledContraction

/-!
# Restrict a labelled quotient to its finite vertex set

For a finite box, the exterior identifies some boxed vertices. Every
candidate edge has its endpoints in the image of the box or at the
ghost. The finite restriction preserves both admissibility and
connectivity of the selected labels.
-/

namespace ArborealGas

open Set
open scoped Sym2

section FiniteRestriction

variable {W L : Type*} [DecidableEq W]

/-- Restrict an ambient vertex to the finite bulk classes, retaining a
separate ghost vertex. Values away from the support play no role. -/
def restrictGhostVertex (C : Finset W) : Option W → Option (↥C)
  | none => none
  | some x => if hx : x ∈ C then some ⟨x, hx⟩ else none

/-- Vertices that are either in the finite bulk classes or at the ghost. -/
def ghostVertexSupported (C : Finset W) : Option W → Prop
  | none => True
  | some x => x ∈ C

@[simp] theorem restrictGhostVertex_none (C : Finset W) :
    restrictGhostVertex C none = none := rfl

@[simp] theorem restrictGhostVertex_some {C : Finset W} {x : W} (hx : x ∈ C) :
    restrictGhostVertex C (some x) = some ⟨x, hx⟩ := by
  simp [restrictGhostVertex, hx]

theorem lift_restrictGhostVertex {C : Finset W} {x : Option W}
    (hx : ghostVertexSupported C x) :
    (restrictGhostVertex C x).map Subtype.val = x := by
  cases x with
  | none => rfl
  | some v => rw [restrictGhostVertex_some hx]; rfl

private theorem restrictGhostVertex_injOn (C : Finset W) :
    {x | ghostVertexSupported C x}.InjOn (restrictGhostVertex C) := by
  intro x hx y hy hxy
  simpa only [lift_restrictGhostVertex hx, lift_restrictGhostVertex hy] using
    congrArg (Option.map (Subtype.val : ↥C → W)) hxy

/-- Restricting to a set supporting all candidate endpoints preserves
the exact forest predicate, including loops and parallel labels. -/
theorem labelledForest_restrictGhostVertex_iff (C : Finset W)
    (p : L → Sym2 (Option W)) (A : Set L)
    (hs : ∀ e ∈ A, ∀ x ∈ p e, ghostVertexSupported C x) :
    labelledForest (fun e => (p e).map (restrictGhostVertex C)) A ↔
      labelledForest p A := by
  apply labelledForest_map_iff_of_injOn
  apply (restrictGhostVertex_injOn C).mono
  rintro x ⟨e, he, y, hep⟩
  exact hs e he x (hep ▸ Sym2.mem_mk_left x y)

private theorem labelledGraph_adj_from_labels {U : Type*}
    {p : L → Sym2 U} {A : Set L} {x y : U} :
    (labelledGraph p A).Adj x y ↔ (∃ e ∈ A, p e = s(x,y)) ∧ x ≠ y :=
  SimpleGraph.fromEdgeSet_adj _

/-- Connectivity of the supported vertices agrees before and after
restricting the labelled graph. -/
theorem labelledGraph_restrictGhostVertex_reachable_iff (C : Finset W)
    (p : L → Sym2 (Option W)) (A : Set L)
    (hs : ∀ e ∈ A, ∀ x ∈ p e, ghostVertexSupported C x)
    {x y : Option W} (hx : ghostVertexSupported C x) (hy : ghostVertexSupported C y) :
    (labelledGraph (fun e => (p e).map (restrictGhostVertex C)) A).Reachable
      (restrictGhostVertex C x) (restrictGhostVertex C y) ↔
      (labelledGraph p A).Reachable x y := by
  let f := restrictGhostVertex C
  let lift := Option.map (Subtype.val : ↥C → W)
  let G := labelledGraph p A
  let H := labelledGraph (fun e => (p e).map f) A
  have hlift : ∀ e ∈ A, ((p e).map f).map lift = p e := by
    intro e he
    rw [Sym2.map_map]
    calc
      _ = (p e).map id := Sym2.map_congr fun a ha => lift_restrictGhostVertex (hs e he a ha)
      _ = _ := congrFun (@Sym2.map_id (Option W)) (p e)
  have hli : Function.Injective lift := Option.map_injective Subtype.val_injective
  let backward : H →g G := {
    toFun := lift
    map_rel' := by
      intro a b hab
      obtain ⟨⟨e, he, hep⟩, hne⟩ := labelledGraph_adj_from_labels.mp hab
      exact labelledGraph_adj_from_labels.mpr
        ⟨⟨e, he, (hlift e he).symm.trans (congrArg (Sym2.map lift) hep)⟩, hli.ne hne⟩ }
  let forward : G →g H := {
    toFun := f
    map_rel' := by
      intro a b hab
      obtain ⟨⟨e, he, hep⟩, hne⟩ := labelledGraph_adj_from_labels.mp hab
      have ha : ghostVertexSupported C a := hs e he a (hep ▸ Sym2.mem_mk_left a b)
      have hb : ghostVertexSupported C b := hs e he b (hep ▸ Sym2.mem_mk_right a b)
      exact labelledGraph_adj_from_labels.mpr
        ⟨⟨e, he, congrArg (Sym2.map f) hep⟩,
          fun h => hne ((restrictGhostVertex_injOn C) ha hb h)⟩ }
  change H.Reachable (f x) (f y) ↔ G.Reachable x y
  constructor
  · intro h
    have hm := h.map backward
    change G.Reachable (lift (f x)) (lift (f y)) at hm
    simpa only [f, lift, lift_restrictGhostVertex hx, lift_restrictGhostVertex hy] using hm
  · exact fun h => h.map forward

end FiniteRestriction

section Box

variable {d : ℕ} {W : Type*} [DecidableEq W]

/-- Bulk vertices of the finite quotient are exactly the exterior
classes represented by at least one boxed site. -/
def boxQuotientClasses (m : ℕ) (cls : Lattice d → W) : Finset W :=
  (boxSites d m).image cls

/-- The candidate endpoint map on the finite quotient and its ghost. -/
def finiteBoxGhostEndpoint (m : ℕ) (cls : Lattice d → W) (e : BoxGhostLabel d) :
    Sym2 (Option (↥(boxQuotientClasses m cls))) :=
  (boxGhostEndpoint cls e).map (restrictGhostVertex (boxQuotientClasses m cls))

theorem ghostVertexSupported_boxGhostEndpoint
    {m : ℕ} {cls : Lattice d → W} {bulk : Finset (Sym2 (Lattice d))}
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    {e : BoxGhostLabel d} (he : e ∈ boxGhostCandidates bulk m) {x : Option W}
    (hx : x ∈ boxGhostEndpoint cls e) :
    ghostVertexSupported (boxQuotientClasses m cls) x := by
  cases e with
  | inl e =>
    have he' := (bulk_mem_boxGhostCandidates e).mp he
    change x ∈ e.map (some ∘ cls) at hx
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hx
    exact Finset.mem_image_of_mem _ (hbulk e he' a ha)
  | inr a =>
    have ha := (mark_mem_boxGhostCandidates a).mp he
    change x ∈ s(none, some (cls a)) at hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · trivial
    · exact Finset.mem_image_of_mem _ ha

/-- The finite quotient gives the very same admissible labelled choices
as the ambient quotient for every subset of the boxed candidates. -/
theorem finiteBoxGhostEndpoint_labelledForest_iff
    {m : ℕ} {cls : Lattice d → W} {bulk : Finset (Sym2 (Lattice d))}
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    {B : Finset (BoxGhostLabel d)} (hB : B ⊆ boxGhostCandidates bulk m) :
    labelledForest (finiteBoxGhostEndpoint m cls) (↑B : Set (BoxGhostLabel d)) ↔
      labelledForest (boxGhostEndpoint cls) (↑B : Set (BoxGhostLabel d)) :=
  labelledForest_restrictGhostVertex_iff _ _ _ fun _ he _ hx =>
    ghostVertexSupported_boxGhostEndpoint hbulk (hB he) hx

theorem boxEdges_endpoints_in_boxSites {d m : ℕ} {e : Sym2 (Lattice d)}
    (he : e ∈ boxEdges d m) {a : Lattice d} (ha : a ∈ e) :
    a ∈ boxSites d m := by
  induction e using Sym2.ind with
  | _ u v =>
    have h := mem_boxEdges.mp he
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact h.1
    · exact h.2.1

/-- Every finite bulk class has a boxed representative supplying a
ghost-edge candidate. -/
theorem finiteBoxGhostEndpoint_ghost_candidate
    {m : ℕ} (cls : Lattice d → W) (bulk : Finset (Sym2 (Lattice d)))
    (v : ↥(boxQuotientClasses m cls)) :
    ∃ e ∈ boxGhostCandidates bulk m, finiteBoxGhostEndpoint m cls e = s(none, some v) := by
  obtain ⟨a,ha,hav⟩ := Finset.mem_image.mp v.property
  have hc : cls a ∈ boxQuotientClasses m cls := Finset.mem_image_of_mem _ ha
  have heq : (⟨cls a,hc⟩ : ↥(boxQuotientClasses m cls)) = v := Subtype.ext hav
  refine ⟨Sum.inr a, (mark_mem_boxGhostCandidates a).mpr ha, ?_⟩
  change s(restrictGhostVertex _ none, restrictGhostVertex _ (some (cls a))) = _
  rw [restrictGhostVertex_none, restrictGhostVertex_some hc, heq]

/-- An edge to the ghost comes from an original mark label, and the
original site lies in the indicated bulk class. -/
theorem finiteBoxGhostEndpoint_eq_ghost_iff
    {m : ℕ} {cls : Lattice d → W} {bulk : Finset (Sym2 (Lattice d))}
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    {e : BoxGhostLabel d} (he : e ∈ boxGhostCandidates bulk m)
    (v : ↥(boxQuotientClasses m cls)) :
    finiteBoxGhostEndpoint m cls e = s(none, some v) ↔
      ∃ a, e = Sum.inr a ∧ cls a = v.val := by
  cases e with
  | inl e =>
    have he' := (bulk_mem_boxGhostCandidates e).mp he
    induction e using Sym2.ind with
    | _ a b =>
      have ha : cls a ∈ boxQuotientClasses m cls :=
        Finset.mem_image_of_mem _ (hbulk _ he' a (Sym2.mem_mk_left _ _))
      have hb : cls b ∈ boxQuotientClasses m cls :=
        Finset.mem_image_of_mem _ (hbulk _ he' b (Sym2.mem_mk_right _ _))
      change s(restrictGhostVertex _ (some (cls a)), restrictGhostVertex _ (some (cls b))) =
        s(none, some v) ↔ _
      simp [restrictGhostVertex_some ha, restrictGhostVertex_some hb, Sym2.eq_iff]
  | inr a =>
    have ha := (mark_mem_boxGhostCandidates a).mp he
    have hcl : cls a ∈ boxQuotientClasses m cls := Finset.mem_image_of_mem _ ha
    change s(restrictGhostVertex _ none, restrictGhostVertex _ (some (cls a))) =
      s(none, some v) ↔ _
    simp [restrictGhostVertex_some hcl, Sym2.eq_iff, Subtype.ext_iff]

theorem torusBoxEdges_endpoints_in_boxSites (scale : TorusScale) {d n : ℕ}
    {e : Sym2 (Lattice d)} (he : e ∈ torusBoxEdges scale d n) {a : Lattice d} (ha : a ∈ e) :
    a ∈ boxSites d (scale.side n) := by
  induction e using Sym2.ind with
  | _ u v =>
    have h := (mem_torusBoxEdges scale n).mp he
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact h.1
    · exact h.2.1

end Box

end ArborealGas
