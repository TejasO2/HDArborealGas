import ArborealGas.GibbsSpecification

/-! # Measurable dependence of the wired Gibbs kernel on the exterior

For a fixed resampling region, its kernel depends on finitely many tests
of equality of exterior classes. This file implements that classification.
-/

open Classical MeasureTheory
open scoped BigOperators Sym2 ENNReal

namespace ArborealGas

private theorem exists_perm_match_on_finset {U V : Type*} (S : Finset U) (f g : U → V)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ g a = g b) :
    ∃ e : Equiv.Perm V, ∀ a ∈ S, e (f a) = g a := by
  classical
  let F := S.image f
  let G := S.image g
  let X := F ∪ G
  let hasF : X → Prop := fun x => x.val ∈ F
  let hasG : X → Prop := fun x => x.val ∈ G
  have hf (y : {x : X // hasF x}) : ∃ a ∈ S, f a = y.val.val :=
    Finset.mem_image.mp y.property
  let a (y : {x : X // hasF x}) := Classical.choose (hf y)
  have ha (y : {x : X // hasF x}) : a y ∈ S ∧ f (a y) = y.val.val :=
    Classical.choose_spec (hf y)
  let toG (y : {x : X // hasF x}) : {x : X // hasG x} :=
    ⟨⟨g (a y), Finset.mem_union_right _ (Finset.mem_image_of_mem g (ha y).1)⟩,
      Finset.mem_image_of_mem g (ha y).1⟩
  have inj : Function.Injective toG := by
    intro y z heq
    apply Subtype.ext
    apply Subtype.ext
    have hgz : g (a y) = g (a z) := congrArg (fun x : {x : X // hasG x} => x.val.val) heq
    exact (ha y).2.symm.trans (((h _ (ha y).1 _ (ha z).1).2 hgz).trans (ha z).2)
  have surj : Function.Surjective toG := by
    intro z
    obtain ⟨b,hb,heq⟩ := Finset.mem_image.mp z.property
    let y : {x : X // hasF x} :=
      ⟨⟨f b, Finset.mem_union_left _ (Finset.mem_image_of_mem f hb)⟩,
        Finset.mem_image_of_mem f hb⟩
    refine ⟨y, Subtype.ext (Subtype.ext ?_)⟩
    exact ((h _ (ha y).1 _ hb).mp (ha y).2).trans heq
  let eG : {x : X // hasF x} ≃ {x : X // hasG x} := Equiv.ofBijective toG ⟨inj,surj⟩
  let eX := eG.extendSubtype
  let incl : X ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨eX.viaFintypeEmbedding incl, fun b hb => ?_⟩
  let x : X := ⟨f b, Finset.mem_union_left _ (Finset.mem_image_of_mem f hb)⟩
  have hx : hasF x := Finset.mem_image_of_mem f hb
  change (eX.viaFintypeEmbedding incl) (incl x) = g b
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image, eG.extendSubtype_apply_of_mem _ hx]
  exact (h _ (ha ⟨x,hx⟩).1 _ hb).mp (ha ⟨x,hx⟩).2

/-- All vertices appearing as endpoints of a chosen set of edge labels. -/
noncomputable def pairVertices {V : Type*} : Sym2 V → Finset V := by
  classical
  exact Sym2.lift ⟨fun a b => {a,b}, fun a b => by simp [Finset.pair_comm]⟩

noncomputable def edgeEndpoints {V : Type*} (B : Finset (Sym2 V)) : Finset V := by
  classical
  exact B.biUnion pairVertices

theorem mem_edgeEndpoints {V : Type*} (B : Finset (Sym2 V)) {a : V}
    {e : Sym2 V} (he : e ∈ B) (ha : a ∈ e) : a ∈ edgeEndpoints B := by
  classical
  refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
  induction e using Sym2.ind with
  | _ x y => simpa [pairVertices, Sym2.mem_iff] using ha

private def image_fromEdgeSet_iso {V : Type*} (e : Equiv.Perm V) (S : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet S ≃g SimpleGraph.fromEdgeSet (Sym2.map e '' S) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨⟨x,hx,h⟩,hne⟩
      change Sym2.map e x = Sym2.map e s(a,b) at h
      exact ⟨(Sym2.map.injective e.injective h) ▸ hx, fun hab => hne (congrArg e hab)⟩
    · rintro ⟨hab,hne⟩
      exact ⟨⟨s(a,b),hab,rfl⟩, fun heq => hne (e.injective heq)⟩

private theorem acyclic_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsAcyclic ↔ H.IsAcyclic := by
  constructor
  · intro ha v p hp
    exact ha (p.map e.symm.toHom) (hp.map e.symm.injective)
  · intro ha v p hp
    exact ha (p.map e.toHom) (hp.map e.injective)

/-- Two exteriors with the same wired partition of the endpoints produce
the same admissible interior forests. -/
theorem wiredAdmissible_congr_on_endpoints {d : ℕ} (E B : Finset (Sym2 (Lattice d)))
    (ω ω' : Configuration d)
    (h : ∀ a ∈ edgeEndpoints B, ∀ b ∈ edgeEndpoints B,
      wiredExteriorClass E ω a = wiredExteriorClass E ω b ↔
        wiredExteriorClass E ω' a = wiredExteriorClass E ω' b) :
    wiredAdmissible E B ω ↔ wiredAdmissible E B ω' := by
  obtain ⟨f,hf⟩ := exists_perm_match_on_finset (edgeEndpoints B)
    (wiredExteriorClass E ω) (wiredExteriorClass E ω') h
  have hm (edge : Sym2 (Lattice d)) (hs : edge ∈ B) :
      Sym2.map f (wiredEdgeImage E ω edge) = wiredEdgeImage E ω' edge := by
    induction edge using Sym2.ind with
    | _ a b =>
      change s(f (wiredExteriorClass E ω a), f (wiredExteriorClass E ω b)) =
        s(wiredExteriorClass E ω' a, wiredExteriorClass E ω' b)
      rw [hf a (mem_edgeEndpoints B hs (Sym2.mem_mk_left a b)),
        hf b (mem_edgeEndpoints B hs (Sym2.mem_mk_right a b))]
  have himg : Sym2.map f '' (wiredEdgeImage E ω '' (↑B : Set (Sym2 (Lattice d)))) =
      wiredEdgeImage E ω' '' (↑B : Set (Sym2 (Lattice d))) := by
    rw [Set.image_image]
    exact Set.image_congr hm
  unfold wiredAdmissible
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply forall_congr'
    intro s
    apply imp_congr_right
    intro hs
    rw [← hm s hs, Sym2.isDiag_map f.injective]
  · constructor
    · intro hi a ha b hb heq
      rw [← hm _ ha, ← hm _ hb] at heq
      exact hi ha hb (Sym2.map.injective f.injective heq)
    · intro hi a ha b hb heq
      apply hi ha hb
      rw [← hm _ ha, ← hm _ hb, heq]
  · rw [← himg]
    exact acyclic_iso (image_fromEdgeSet_iso f _)

theorem measurableSet_wiredAdmissible {d : ℕ} (E B : Finset (Sym2 (Lattice d))) :
    MeasurableSet[exteriorMeasurableSpace E] {ω | wiredAdmissible E B ω} := by
  classical
  let A := edgeEndpoints B
  let Pattern := A → A → Bool
  let Part (P : Pattern) : Set (Configuration d) :=
    ⋂ i : A, ⋂ j : A, if P i j = true then
      {ω | wiredExteriorClass E ω i.val = wiredExteriorClass E ω j.val}
      else {ω | wiredExteriorClass E ω i.val = wiredExteriorClass E ω j.val}ᶜ
  have hPart : ∀ P, MeasurableSet[exteriorMeasurableSpace E] (Part P) := by
    intro P
    dsimp [Part]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    split
    · exact measurableSet_wiredExteriorClass_eq E _ _
    · exact (measurableSet_wiredExteriorClass_eq E _ _).compl
  let Good (P : Pattern) : Set (Configuration d) :=
    if ∃ ω ∈ Part P, wiredAdmissible E B ω then Part P else ∅
  have heq : {ω | wiredAdmissible E B ω} = ⋃ P : Pattern, Good P := by
    ext ω
    constructor
    · intro hω
      let P : Pattern := fun i j => decide (wiredExteriorClass E ω i.val =
        wiredExteriorClass E ω j.val)
      have hw : ω ∈ Part P := by
        simp only [Part, Set.mem_iInter, P]
        intro i j
        by_cases he : wiredExteriorClass E ω i.val = wiredExteriorClass E ω j.val <;>
          simp [he]
      apply Set.mem_iUnion.mpr
      refine ⟨P, ?_⟩
      dsimp only [Good]
      rw [if_pos ⟨ω, hw, hω⟩]
      exact hw
    · intro hw
      obtain ⟨P,hP⟩ := Set.mem_iUnion.mp hw
      by_cases hgood : ∃ ω ∈ Part P, wiredAdmissible E B ω
      · dsimp only [Good] at hP
        rw [if_pos hgood] at hP
        obtain ⟨w, hw, ha⟩ := hgood
        apply (wiredAdmissible_congr_on_endpoints E B w ω ?_).mp ha
        intro i hi j hj
        have hx := Set.mem_iInter.mp (Set.mem_iInter.mp hw ⟨i,hi⟩) ⟨j,hj⟩
        have hy := Set.mem_iInter.mp (Set.mem_iInter.mp hP ⟨i,hi⟩) ⟨j,hj⟩
        by_cases hP' : P ⟨i,hi⟩ ⟨j,hj⟩ = true
        · rw [if_pos hP'] at hx hy
          exact iff_of_true hx hy
        · rw [if_neg hP'] at hx hy
          exact iff_of_false hx hy
      · simp [Good,hgood] at hP
  rw [heq]
  exact MeasurableSet.iUnion (fun P => by
    unfold Good
    split
    · exact hPart P
    · exact @MeasurableSet.empty (Configuration d) (exteriorMeasurableSpace E))

theorem measurable_wiredLocalProbability {d : ℕ} (β : ℝ)
    (E B : Finset (Sym2 (Lattice d))) :
    Measurable[exteriorMeasurableSpace E] (wiredLocalProbability β E B) := by
  have hweight (A : Finset (Sym2 (Lattice d))) :
      Measurable[exteriorMeasurableSpace E] (wiredWeight β E A) :=
    Measurable.ite (measurableSet_wiredAdmissible E A) measurable_const measurable_const
  unfold wiredLocalProbability wiredPartition
  by_cases h : B ⊆ E
  · simp only [h, if_true]
    exact ENNReal.measurable_ofReal.comp
      ((hweight B).div (Finset.measurable_sum _ (fun A _ => hweight A)))
  · simp only [h, if_false]
    exact measurable_const

end ArborealGas
