import ArborealGas.BoundaryKernel
import ArborealGas.ForestEdits
import ArborealGas.WiredFieldMerge

/-! The wired quotient remembers exactly the augmented classes after resampling. -/

namespace ArborealGas

open SimpleGraph
open scoped Sym2

/-- Connect the exterior classes by the selected labelled bulk edges. -/
noncomputable def wiredQuotientBulk {d : ℕ} (E B : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) : SimpleGraph (Option (Set (Lattice d))) :=
  fromEdgeSet (wiredEdgeImage E ω '' (↑B : Set (Sym2 (Lattice d))))

private theorem infinite_exterior_component_of_infinite_replacement {d : ℕ}
    (E B : Finset (Sym2 (Lattice d))) (ω : Configuration d) (a : Lattice d)
    (hi : (tree (replaceInterior E B ω) a).Infinite) :
    ∃ b, (replaceInterior E B ω).Reachable a b ∧
      (tree (exteriorConfiguration E ω) b).Infinite := by
  classical
  by_contra! h
  let D := exteriorConfiguration E ω
  let R := replaceInterior E B ω
  let T := insert a (edgeEndpoints B)
  let U := T.filter (fun i => R.Reachable a i)
  let V := ⋃ i : ↑U, tree D i.val
  have hD : @LE.le (SimpleGraph (Lattice d)) inferInstance D R := le_sup_left
  have hV : V.Finite := Set.finite_iUnion (fun i : ↑U =>
    Set.not_infinite.mp (h _ (Finset.mem_filter.mp i.property).2))
  have hV' (y : Lattice d) : y ∈ V ↔ ∃ i ∈ U, D.Reachable i y := by
    simp only [V, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨i, hi', hy⟩
      exact ⟨i, hi', (ConnectedComponent.eq.mp
        (show D.connectedComponentMk y = D.connectedComponentMk i from hy)).symm⟩
    · rintro ⟨i, hi', hy⟩
      exact ⟨i, hi', ConnectedComponent.eq.mpr hy.symm⟩
  apply hi
  apply hV.subset
  intro b hb
  have hab : R.Reachable a b :=
    (ConnectedComponent.eq.mp
      (show R.connectedComponentMk b = R.connectedComponentMk a from hb)).symm
  refine reachable_preserves (fun v => v ∈ V) ?_ hab
    ((hV' a).mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Reachable.rfl⟩,
      Reachable.rfl⟩)
  intro x y hxy hx
  obtain ⟨i, hi', hix⟩ := (hV' x).mp hx
  rcases hxy with hxy | hxy
  · exact (hV' y).mpr ⟨i, hi', hix.trans hxy.reachable⟩
  · have hyT : y ∈ T := Finset.mem_insert_of_mem
      (mem_edgeEndpoints B hxy.1 (by simp))
    have hay := (Finset.mem_filter.mp hi').2.trans
      ((hix.mono hD).trans (show R.Adj x y from Or.inr hxy).reachable)
    exact (hV' y).mpr ⟨y, Finset.mem_filter.mpr ⟨hyT, hay⟩, Reachable.rfl⟩

/-- Physical augmented connectivity after replacement agrees with ordinary
connectivity among the exterior classes after inserting the same bulk labels. -/
theorem wiredAugmentedClass_eq_iff_quotientReachable {d : ℕ}
    (E B : Finset (Sym2 (Lattice d))) (ω : Configuration d) (a b : Lattice d) :
    wiredAugmentedClass (replaceInterior E B ω) a = wiredAugmentedClass (replaceInterior E B ω) b ↔
      (wiredQuotientBulk E B ω).Reachable (wiredExteriorClass E ω a) (wiredExteriorClass E ω b) := by
  classical
  let D := exteriorConfiguration E ω
  let R := replaceInterior E B ω
  let c := wiredExteriorClass E ω
  let H := wiredQuotientBulk E B ω
  have hD : @LE.le (SimpleGraph (Lattice d)) inferInstance D R := le_sup_left
  have class_eq {x y : Lattice d} (h : c x = c y) :
      wiredAugmentedClass R x = wiredAugmentedClass R y :=
    wiredAugmentedClass_eq_of_le hD ((wiredAugmentedClass_eq_iff D x y).mpr
      ((wiredExteriorClass_eq_iff E ω x y).mp h))
  have of_physical {x y : Lattice d} (h : R.Reachable x y) : H.Reachable (c x) (c y) := by
    refine reachable_preserves (fun z => H.Reachable (c x) (c z)) ?_ h Reachable.rfl
    intro u v huv hu
    rcases huv with hExt | hBulk
    · have heq : c u = c v := (wiredExteriorClass_eq_iff E ω u v).mpr
        (Or.inl ((tree_eq_iff_reachable D u v).mpr hExt.reachable))
      rwa [← heq]
    · by_cases heq : c u = c v
      · rwa [← heq]
      · apply hu.trans
        apply Adj.reachable
        exact ⟨⟨s(u,v), hBulk.1, rfl⟩, heq⟩
  change wiredAugmentedClass R a = wiredAugmentedClass R b ↔ H.Reachable (c a) (c b)
  constructor
  · intro h
    rcases (wiredAugmentedClass_eq_iff R a b).mp h with htree | ⟨ha,hb⟩
    · exact of_physical ((tree_eq_iff_reachable R a b).mp htree)
    · obtain ⟨u, hau, hu⟩ := infinite_exterior_component_of_infinite_replacement E B ω a ha
      obtain ⟨v, hbv, hv⟩ := infinite_exterior_component_of_infinite_replacement E B ω b hb
      have heq : c u = c v := (wiredExteriorClass_eq_iff E ω u v).mpr (Or.inr ⟨hu,hv⟩)
      exact (of_physical hau).trans (heq.symm ▸ (of_physical hbv).symm)
  · intro hr
    let P (z : Option (Set (Lattice d))) :=
      ∀ x : Lattice d, c x = z → wiredAugmentedClass R a = wiredAugmentedClass R x
    have hstep : ∀ ⦃u v⦄, H.Adj u v → P u → P v := by
      intro u v huv hu y hy
      obtain ⟨e, he, heq⟩ := huv.1
      induction e using Sym2.ind with
      | _ x z =>
        change s(c x,c z) = s(u,v) at heq
        have hreach : R.Reachable x z :=
          (show R.Adj x z from Or.inr ⟨he, fun h => huv.2
            ((Sym2.eq_iff.mp heq).elim
              (fun h' => h'.1.symm.trans ((congrArg c h).trans h'.2))
              (fun h' => h'.2.symm.trans ((congrArg c h).symm.trans h'.1)))⟩).reachable
        have hw := (wiredAugmentedClass_eq_iff R x z).mpr
          (Or.inl ((tree_eq_iff_reachable R x z).mpr hreach))
        rcases Sym2.eq_iff.mp heq with ⟨hxu,hzv⟩ | ⟨hxv,hzu⟩
        · exact (hu x hxu).trans (hw.trans (class_eq (hzv.trans hy.symm)))
        · exact (hu z hzu).trans (hw.symm.trans (class_eq (hxv.trans hy.symm)))
    have ha : P (c a) := fun x hx => class_eq hx.symm
    exact reachable_preserves P hstep hr ha b rfl

/-- The finitely many wired exterior classes represented in the volume. -/
noncomputable def finiteWiredClasses {d : ℕ} (E : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) (V : Finset (Lattice d)) : Finset (Option (Set (Lattice d))) := by
  classical
  exact V.image (wiredExteriorClass E ω)

/-- The class of a site of the volume, in the finite quotient. -/
noncomputable def finiteWiredClass {d : ℕ} (E : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) (V : Finset (Lattice d)) (a : ↑V) : ↑(finiteWiredClasses E ω V) := by
  classical
  exact ⟨wiredExteriorClass E ω a, Finset.mem_image.mpr ⟨a, a.property, rfl⟩⟩

private theorem reachable_induce_iff_of_edges_inside {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : ∀ ⦃u v⦄, G.Adj u v → v ∈ S) (a b : S) :
    (G.induce S).Reachable a b ↔ G.Reachable a.val b.val := by
  constructor
  · exact fun h => h.map (Embedding.induce S).toHom
  · rintro ⟨p⟩
    have castWalk {u v} (q : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S) :
        Nonempty ((G.induce S).Walk ⟨u,hu⟩ ⟨v,hv⟩) := by
      induction q with
      | nil => exact ⟨.nil⟩
      | @cons u v w h q ih =>
        obtain ⟨q'⟩ := ih (hS h) hv
        exact ⟨.cons (show (G.induce S).Adj ⟨u,hu⟩ ⟨v,hS h⟩ from h) q'⟩
    exact castWalk p a.property b.property

/-- The finite quotient gives the same class relation when the resampled
edges have endpoints in the volume. -/
theorem wiredAugmentedClass_eq_iff_finiteQuotientReachable {d : ℕ}
    (E B : Finset (Sym2 (Lattice d))) (ω : Configuration d) (V : Finset (Lattice d))
    (hV : edgeEndpoints B ⊆ V) (a b : ↑V) :
    wiredAugmentedClass (replaceInterior E B ω) a = wiredAugmentedClass (replaceInterior E B ω) b ↔
      ((wiredQuotientBulk E B ω).induce (↑(finiteWiredClasses E ω V) : Set _)).Reachable
        (finiteWiredClass E ω V a) (finiteWiredClass E ω V b) := by
  classical
  rw [wiredAugmentedClass_eq_iff_quotientReachable, reachable_induce_iff_of_edges_inside]
  · rfl
  · intro x y h
    obtain ⟨e, he, heq⟩ := h.1
    induction e using Sym2.ind with
    | _ u v =>
      change s(wiredExteriorClass E ω u, wiredExteriorClass E ω v) = s(x,y) at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl,_⟩
      · exact Finset.mem_image.mpr ⟨v, hV (mem_edgeEndpoints B he (by simp)), rfl⟩
      · exact Finset.mem_image.mpr ⟨u, hV (mem_edgeEndpoints B he (by simp)), rfl⟩

end ArborealGas
