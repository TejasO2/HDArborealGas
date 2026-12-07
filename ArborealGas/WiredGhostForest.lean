import ArborealGas.BoundaryPinModel
import ArborealGas.LabelledContraction
import ArborealGas.MarkedForest
import ArborealGas.WiredQuotient

/-! Mark choices in the finite wired resampling graph. -/

namespace ArborealGas

open SimpleGraph
open scoped Sym2

/-- The bulk graph and the image of the site marks determine the simple
graph underlying the marked labelled configuration. -/
theorem labelledGraph_boxGhostEndpoint {d : ℕ} {W : Type*} [DecidableEq W]
    (cls : Lattice d → W) (B : Finset (Sym2 (Lattice d))) (M : Finset (Lattice d)) :
    labelledGraph (boxGhostEndpoint cls) (↑(B.disjSum M) : Set (BoxGhostLabel d)) =
      setGhostMarks (labelledGraph (Sym2.map cls) (↑B : Set (Sym2 (Lattice d)))) (M.image cls) := by
  classical
  have hMark (b : W) :
      (labelledGraph (boxGhostEndpoint cls) (↑(B.disjSum M) : Set (BoxGhostLabel d))).Adj
        none (some b) ↔ b ∈ M.image cls := by
    change ((∃ e ∈ B.disjSum M, boxGhostEndpoint cls e = s(none,some b)) ∧ _) ↔ b ∈ M.image cls
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨e,he,heq⟩
      cases e with
      | inl e =>
        induction e using Sym2.ind with
        | _ x y =>
          change s(some (cls x),some (cls y)) = s(none,some b) at heq
          simp [Sym2.eq_iff] at heq
      | inr x =>
        change s(none,some (cls x)) = s(none,some b) at heq
        exact Finset.mem_image.mpr ⟨x, Finset.inr_mem_disjSum.mp he, by simpa [Sym2.eq_iff] using heq⟩
    · rintro hm
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
      exact ⟨Sum.inr x, Finset.inr_mem_disjSum.mpr hx, rfl⟩
  ext a b
  cases a with
  | none =>
    cases b with
    | none => exact ⟨fun h => False.elim (h.ne rfl), False.elim⟩
    | some b => exact hMark b
  | some a =>
    cases b with
    | none => exact (adj_comm _ _ _).trans (hMark a)
    | some b =>
      change ((∃ e ∈ B.disjSum M, boxGhostEndpoint cls e = s(some a,some b)) ∧ _) ↔
        (∃ e ∈ B, Sym2.map cls e = s(a,b)) ∧ a ≠ b
      simp only [ne_eq, Option.some.injEq]
      apply and_congr_left'
      constructor
      · rintro ⟨e,he,heq⟩
        cases e with
        | inl e =>
          refine ⟨e, Finset.inl_mem_disjSum.mp he, ?_⟩
          apply Sym2.map.injective (Option.some_injective W)
          rw [Sym2.map_map]
          exact heq
        | inr x =>
          change s(none,some (cls x)) = s(some a,some b) at heq
          simp [Sym2.eq_iff] at heq
      · rintro ⟨e,he,heq⟩
        refine ⟨Sum.inl e, Finset.inl_mem_disjSum.mpr he, ?_⟩
        have h := congrArg (Sym2.map (some : W → Option W)) heq
        rw [Sym2.map_map] at h
        exact h

/-- For fixed interior bulk labels, the site marks are allowed exactly
when the wired bulk is a forest and the sites mark distinct components. -/
theorem labelledForest_wiredGhost_iff {d : ℕ}
    (E B : Finset (Sym2 (Lattice d))) (ω : Configuration d) (M : Finset (Lattice d)) :
    labelledForest (boxGhostEndpoint (wiredExteriorClass E ω))
      (↑(B.disjSum M) : Set (BoxGhostLabel d)) ↔
      wiredAdmissible E B ω ∧ (↑M : Set (Lattice d)).InjOn
        (wiredAugmentedClass (replaceInterior E B ω)) := by
  classical
  let cls := wiredExteriorClass E ω
  let H := wiredQuotientBulk E B ω
  let marks := M.image cls
  let K := setGhostMarks H marks
  have hGraph : labelledGraph (boxGhostEndpoint cls) (↑(B.disjSum M) : Set _) = K :=
    by simpa only [K, H, marks, wiredQuotientBulk, labelledGraph, wiredEdgeImage, cls] using
      (labelledGraph_boxGhostEndpoint cls B M)
  have hmap (x y : Lattice d) :
      H.Reachable (cls x) (cls y) ↔
        wiredAugmentedClass (replaceInterior E B ω) x =
          wiredAugmentedClass (replaceInterior E B ω) y :=
    (wiredAugmentedClass_eq_iff_quotientReachable E B ω x y).symm
  have hBulkMap (e : Sym2 (Lattice d)) :
      boxGhostEndpoint cls (Sum.inl e) = Sym2.map some (wiredEdgeImage E ω e) := by
    change Sym2.map (some ∘ cls) e = Sym2.map some (Sym2.map cls e)
    rw [Sym2.map_map]
  have hBulkDiag (e : Sym2 (Lattice d)) :
      (boxGhostEndpoint cls (Sum.inl e)).IsDiag ↔ (wiredEdgeImage E ω e).IsDiag := by
    induction e using Sym2.ind with
    | _ x y => simp [boxGhostEndpoint,wiredEdgeImage,cls, Sym2.mk_isDiag_iff]
  constructor
  · rintro ⟨hLoop,hInj,hAcyc⟩
    rw [hGraph] at hAcyc
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · exact fun e he hd => hLoop _ (Finset.inl_mem_disjSum.mpr he) ((hBulkDiag e).mpr hd)
    · intro e he f hf hef
      have hp : boxGhostEndpoint cls (Sum.inl e) = boxGhostEndpoint cls (Sum.inl f) := by
        rw [hBulkMap,hBulkMap,hef]
      exact Sum.inl.inj (hInj (Finset.inl_mem_disjSum.mpr he) (Finset.inl_mem_disjSum.mpr hf) hp)
    · intro v p hp
      let e := bulkEmbedding K
      exact hAcyc (p.map e.toHom) (hp.map e.injective)
    · intro x hx y hy hxy
      have hconn := (hmap x y).mpr hxy
      have hcx : K.Adj (some (cls x)) none := Finset.mem_image.mpr ⟨x,hx,rfl⟩
      have hcy : K.Adj (some (cls y)) none := Finset.mem_image.mpr ⟨y,hy,rfl⟩
      have hce := torusGhostMark_unique hAcyc hconn hcx hcy
      have he : boxGhostEndpoint cls (Sum.inr x) = boxGhostEndpoint cls (Sum.inr y) := by
        simp [boxGhostEndpoint, hce]
      exact Sum.inr.inj (hInj (Finset.inr_mem_disjSum.mpr hx) (Finset.inr_mem_disjSum.mpr hy) he)
  · rintro ⟨⟨hLoop,hInj,hAcyc⟩,hDistinct⟩
    refine ⟨?_,?_,?_⟩
    · intro e he
      cases e with
      | inl e => exact (hBulkDiag e).not.mpr (hLoop e (Finset.inl_mem_disjSum.mp he))
      | inr a => simp [boxGhostEndpoint, Sym2.mk_isDiag_iff]
    · intro e he f hf hef
      cases e with
      | inl e =>
        cases f with
        | inl f =>
          rw [hBulkMap,hBulkMap] at hef
          exact congrArg Sum.inl (hInj (Finset.inl_mem_disjSum.mp he) (Finset.inl_mem_disjSum.mp hf)
            (Sym2.map.injective (Option.some_injective (Option (Set (Lattice d)))) hef))
        | inr y =>
          induction e using Sym2.ind with
          | _ u v => simp [boxGhostEndpoint, Sym2.eq_iff] at hef
      | inr x =>
        cases f with
        | inl f =>
          induction f using Sym2.ind with
          | _ u v => simp [boxGhostEndpoint, Sym2.eq_iff] at hef
        | inr y =>
          have hc : cls x = cls y := by simpa [boxGhostEndpoint, Sym2.eq_iff] using hef
          have hr : H.Reachable (cls x) (cls y) := hc ▸ Reachable.rfl
          exact congrArg Sum.inr (hDistinct (Finset.inr_mem_disjSum.mp he) (Finset.inr_mem_disjSum.mp hf) ((hmap x y).mp hr))
    · rw [hGraph]
      apply isAcyclic_setGhostMarks H marks hAcyc
      intro x y hx hy hxy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact congrArg cls (hDistinct hu hv ((hmap u v).mp hxy))

end ArborealGas
