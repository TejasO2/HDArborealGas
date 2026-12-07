import ArborealGas.BoundaryMarkLaw
import ArborealGas.MarkedTorus
import ArborealGas.RetainedPressure

/-! # The torus mark law in the fundamental box -/

namespace ArborealGas

open Classical SimpleGraph Set
open scoped BigOperators Sym2

variable {d n : ℕ} (scale : TorusScale)

/-- Bulk labels have weight `β` and site-mark labels have weight `h`. -/
def boxGhostConstantWeight (β h : ℝ) : BoxGhostLabel d → ℝ :=
  Sum.elim (fun _ => β) (fun _ => h)

theorem boxGhostConstantWeight_nonneg {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (e : BoxGhostLabel d) : 0 ≤ boxGhostConstantWeight β h e := by
  cases e
  · exact hβ
  · exact hh

private noncomputable abbrev torusCandidates (scale : TorusScale) (d n : ℕ) :=
  boxGhostCandidates (torusBoxEdges scale d n) (scale.side n)

private theorem toLeft_subset_torusBoxEdges {A : Finset (BoxGhostLabel d)}
    (hA : A ⊆ torusCandidates scale d n) : A.toLeft ⊆ torusBoxEdges scale d n :=
  fun e he => (bulk_mem_boxGhostCandidates e).mp (hA (Finset.mem_toLeft.mp he))

private theorem toRight_subset_boxSites {A : Finset (BoxGhostLabel d)}
    (hA : A ⊆ torusCandidates scale d n) : A.toRight ⊆ boxSites d (scale.side n) :=
  fun a ha => (mark_mem_boxGhostCandidates a).mp (hA (Finset.mem_toRight.mp ha))

private noncomputable def torusFromBoxLabels (A : Finset (BoxGhostLabel d)) :
    SimpleGraph (Option (TorusSite scale d n)) :=
  setGhostMarks (torusBulkFromLabels scale d n A.toLeft)
    ((boxMarkObservation A).map (fundamentalBoxEquiv scale d n).toEmbedding)

private theorem toRight_card_boxMarkObservation {A : Finset (BoxGhostLabel d)}
    (hA : A ⊆ torusCandidates scale d n) :
    A.toRight.card = (boxMarkObservation (m := scale.side n) A).card := by
  let emb : BoxSite d (scale.side n) ↪ Lattice d := ⟨Subtype.val, Subtype.val_injective⟩
  have hMap : (boxMarkObservation A).map emb = A.toRight := by
    ext a
    simp only [Finset.mem_map, mem_boxMarkObservation, Finset.mem_toRight]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ha
      exact ⟨⟨a, toRight_subset_boxSites scale hA (Finset.mem_toRight.mpr ha)⟩, ha, rfl⟩
  rw [← hMap, Finset.card_map]

private theorem torusFromBoxLabels_le {A : Finset (BoxGhostLabel d)}
    (hA : A ⊆ torusCandidates scale d n) :
    torusFromBoxLabels (n := n) scale A ≤ markedTorusGraph scale d n := by
  intro a b hab
  cases a <;> cases b
  · exact hab
  · trivial
  · trivial
  · exact torusBulkFromLabels_le scale (toLeft_subset_torusBoxEdges scale hA) hab

private theorem bulk_endpoint_eq_map (e : Sym2 (Lattice d)) :
    boxGhostEndpoint (torusSite scale n) (Sum.inl e) =
      (Sym2.map (torusSite scale n) e).map some := (Sym2.map_map e).symm

private theorem bulk_endpoint_ne_ghost (e : Sym2 (Lattice d)) (a : TorusSite scale d n) :
    boxGhostEndpoint (torusSite scale n) (Sum.inl e) ≠ s(some a,none) := by
  induction e using Sym2.ind with
  | _ x y =>
    intro h
    change s(some (torusSite scale n x),some (torusSite scale n y)) = s(some a,none) at h
    rcases Sym2.eq_iff.mp h with h | h
    · cases h.2
    · cases h.1

private theorem mark_endpoint_ne_bulk (x : Lattice d) (a b : TorusSite scale d n) :
    boxGhostEndpoint (torusSite scale n) (Sum.inr x) ≠ s(some a,some b) := by
  intro h
  change s(none,some (torusSite scale n x)) = s(some a,some b) at h
  rcases Sym2.eq_iff.mp h with h | h <;> cases h.1

private theorem torusEndpoint_mem_host {l : BoxGhostLabel d}
    (hl : l ∈ torusCandidates scale d n) :
    boxGhostEndpoint (torusSite scale n) l ∈ (markedTorusGraph scale d n).edgeSet := by
  cases l with
  | inl e =>
    have he := (bulk_mem_boxGhostCandidates e).mp hl
    induction e using Sym2.ind with
    | _ a b =>
      exact (mem_torusBoxEdges scale n).mp he |>.2.2
  | inr a => trivial

private theorem torusEndpoint_injOn :
    (↑(torusCandidates scale d n) : Set (BoxGhostLabel d)).InjOn
      (boxGhostEndpoint (torusSite scale n)) := by
  intro l hl k hk heq
  cases l with
  | inl e =>
    cases k with
    | inl f =>
      rw [bulk_endpoint_eq_map, bulk_endpoint_eq_map] at heq
      have hm := Sym2.map.injective (Option.some_injective _) heq
      exact congrArg Sum.inl (torusBoxEdgeMap_injOn scale d n
        ((bulk_mem_boxGhostCandidates e).mp hl) ((bulk_mem_boxGhostCandidates f).mp hk) hm)
    | inr b =>
      exact (bulk_endpoint_ne_ghost scale e (torusSite scale n b)
        (heq.trans Sym2.eq_swap)).elim
  | inr a =>
    cases k with
    | inl f =>
      exact (bulk_endpoint_ne_ghost scale f (torusSite scale n a)
        (heq.symm.trans Sym2.eq_swap)).elim
    | inr b =>
      change s(none,some (torusSite scale n a)) = s(none,some (torusSite scale n b)) at heq
      rcases Sym2.eq_iff.mp heq with he | he
      · exact congrArg Sum.inr (torusSite_injOn_boxSites scale n
          ((mark_mem_boxGhostCandidates a).mp hl) ((mark_mem_boxGhostCandidates b).mp hk)
          (Option.some.inj he.2))
      · cases he.1

private theorem torusLabelledGraph_eq {A : Finset (BoxGhostLabel d)}
    (hA : A ⊆ torusCandidates scale d n) :
    labelledGraph (boxGhostEndpoint (torusSite scale n)) (↑A : Set (BoxGhostLabel d)) =
      torusFromBoxLabels (n := n) scale A := by
  have hGhost (a : TorusSite scale d n) :
      (labelledGraph (boxGhostEndpoint (torusSite scale n)) (↑A : Set (BoxGhostLabel d))).Adj
        (some a) none ↔ a ∈ (boxMarkObservation A).map (fundamentalBoxEquiv scale d n).toEmbedding := by
    rw [labelledGraph, SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨⟨e, he, hEq⟩, _⟩
      cases e with
      | inl e => exact (bulk_endpoint_ne_ghost scale e a hEq).elim
      | inr b =>
        have hBox : b ∈ boxSites d (scale.side n) := (mark_mem_boxGhostCandidates b).mp (hA he)
        change s(none,some (torusSite scale n b)) = s(some a,none) at hEq
        rcases Sym2.eq_iff.mp hEq with h | h
        · cases h.1
        · exact Finset.mem_map.mpr ⟨⟨b,hBox⟩, (mem_boxMarkObservation _ _).mpr he,
            Option.some.inj h.2⟩
    · intro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp h
      refine ⟨⟨Sum.inr b.val, (mem_boxMarkObservation _ _).mp hb, ?_⟩, by simp⟩
      exact Sym2.eq_swap
  ext a b
  cases a with
  | none =>
    cases b with
    | none => simp
    | some b =>
      rw [SimpleGraph.adj_comm (u := none)]
      exact hGhost b
  | some a =>
    cases b with
    | none => exact hGhost a
    | some b =>
      change (labelledGraph (boxGhostEndpoint (torusSite scale n)) (↑A : Set (BoxGhostLabel d))).Adj
          (some a) (some b) ↔ (torusBulkFromLabels scale d n A.toLeft).Adj a b
      rw [labelledGraph, torusBulkFromLabels, SimpleGraph.fromEdgeSet_adj,
        SimpleGraph.fromEdgeSet_adj]
      constructor
      · rintro ⟨⟨e, he, hEq⟩, hNe⟩
        cases e with
        | inr x => exact (mark_endpoint_ne_bulk scale x a b hEq).elim
        | inl e =>
          rw [bulk_endpoint_eq_map] at hEq
          exact ⟨⟨e, Finset.mem_toLeft.mpr he, Sym2.map.injective (Option.some_injective _) hEq⟩,
            fun h => hNe (congrArg some h)⟩
      · rintro ⟨⟨e, he, hEq⟩, hNe⟩
        refine ⟨⟨Sum.inl e, Finset.mem_toLeft.mp he, ?_⟩, fun h => hNe (Option.some.inj h)⟩
        rw [bulk_endpoint_eq_map, hEq]
        rfl

private theorem canonical_used_vertex {A : Finset (BoxGhostLabel d)}
    (hA : A ⊆ torusCandidates scale d n) {x : Lattice d}
    (hx : some x ∈ labelledVertices (boxGhostEndpoint id) (↑A : Set (BoxGhostLabel d))) :
    x ∈ boxSites d (scale.side n) := by
  obtain ⟨e, he, y, hEq⟩ := hx
  cases e with
  | inl e =>
    have hb := (bulk_mem_boxGhostCandidates e).mp (hA he)
    induction e using Sym2.ind with
    | _ a b =>
      have hBox := (mem_torusBoxEdges scale n).mp hb
      change s(some a,some b) = s(some x,y) at hEq
      rcases Sym2.eq_iff.mp hEq with h | h
      · exact Option.some.inj h.1 ▸ hBox.1
      · exact Option.some.inj h.2 ▸ hBox.2.1
  | inr a =>
    change s(none,some a) = s(some x,y) at hEq
    rcases Sym2.eq_iff.mp hEq with h | h
    · cases h.1
    · exact Option.some.inj h.2 ▸ (mark_mem_boxGhostCandidates a).mp (hA he)

private theorem torusBoxLabel_forest_iff {A : Finset (BoxGhostLabel d)}
    (hA : A ⊆ torusCandidates scale d n) :
    labelledForest (boxGhostEndpoint id) (↑A : Set (BoxGhostLabel d)) ↔
      (torusFromBoxLabels (n := n) scale A).IsAcyclic := by
  have hInj : (labelledVertices (boxGhostEndpoint id) (↑A : Set (BoxGhostLabel d))).InjOn
      (Option.map (torusSite scale n)) := by
    intro a ha b hb heq
    cases a with
    | none => cases b <;> simp_all
    | some a =>
      cases b with
      | none => simp at heq
      | some b => exact congrArg some (torusSite_injOn_boxSites scale n
          (canonical_used_vertex scale hA ha) (canonical_used_vertex scale hA hb)
          (Option.some.inj heq))
  have hRename := labelledForest_map_iff_of_injOn (boxGhostEndpoint id) (↑A : Set (BoxGhostLabel d))
    (Option.map (torusSite scale n)) hInj
  have hMap : (fun e : BoxGhostLabel d =>
      (boxGhostEndpoint id e).map (Option.map (torusSite scale n))) =
      boxGhostEndpoint (torusSite scale n) := by
    funext e
    cases e with
    | inl e =>
      induction e using Sym2.ind
      rfl
    | inr a => rfl
  rw [hMap] at hRename
  rw [← hRename, labelledForest, torusLabelledGraph_eq scale hA]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · intro e he
    exact (markedTorusGraph scale d n).not_isDiag_of_mem_edgeSet (torusEndpoint_mem_host scale (hA he))
  · exact (torusEndpoint_injOn scale).mono hA

private theorem torusBoxLabel_weight {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    {A : Finset (BoxGhostLabel d)} (hA : A ⊆ torusCandidates scale d n) :
    labelledProductWeight (fun B => labelledForest (boxGhostEndpoint id) (↑B : Set (BoxGhostLabel d)))
      (boxGhostConstantWeight β h) A = torusForestWeight scale d n β h (torusFromBoxLabels (n := n) scale A) := by
  rw [labelledProductWeight, torusForestWeight, torusBoxLabel_forest_iff scale hA]
  simp only [torusFromBoxLabels_le scale hA, true_and, max_eq_right hβ, max_eq_right hh]
  split_ifs
  · change (∏ e ∈ A, boxGhostConstantWeight β h e) =
      β ^ (torusBulk (torusFromBoxLabels (n := n) scale A)).edgeSet.ncard *
        h ^ (ghostMarks (torusFromBoxLabels (n := n) scale A)).card
    rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
    simp only [boxGhostConstantWeight, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
      torusFromBoxLabels, bulk_setGhostMarks, torusBulkFromLabels_ncard scale
        (toLeft_subset_torusBoxEdges scale hA), ghostMarks_setGhostMarks,
      Finset.card_map, toRight_card_boxMarkObservation scale hA]
  · rfl

private theorem torusFromBoxLabels_inj {A B : Finset (BoxGhostLabel d)}
    (hA : A ⊆ torusCandidates scale d n) (hB : B ⊆ torusCandidates scale d n)
    (h : torusFromBoxLabels (n := n) scale A = torusFromBoxLabels (n := n) scale B) : A = B := by
  have hLeft : A.toLeft = B.toLeft := torusBulkFromLabels_inj scale
    (toLeft_subset_torusBoxEdges scale hA) (toLeft_subset_torusBoxEdges scale hB)
    (congrArg torusBulk h)
  have hMarks := congrArg ghostMarks h
  simp only [torusFromBoxLabels, ghostMarks_setGhostMarks] at hMarks
  have hObs := Finset.map_injective _ hMarks
  ext e
  cases e with
  | inl e =>
    rw [← Finset.mem_toLeft (u := A), ← Finset.mem_toLeft (u := B), hLeft]
  | inr a =>
    by_cases ha : a ∈ boxSites d (scale.side n)
    · let x : BoxSite d (scale.side n) := ⟨a,ha⟩
      change Sum.inr x.val ∈ A ↔ Sum.inr x.val ∈ B
      rw [← mem_boxMarkObservation A x, ← mem_boxMarkObservation B x, hObs]
    · have hnA : Sum.inr a ∉ A := fun h => ha ((mark_mem_boxGhostCandidates a).mp (hA h))
      have hnB : Sum.inr a ∉ B := fun h => ha ((mark_mem_boxGhostCandidates a).mp (hB h))
      simp [hnA, hnB]

private theorem torusFromBoxLabels_surj (G : SimpleGraph (Option (TorusSite scale d n)))
    (hG : G ≤ markedTorusGraph scale d n) :
    ∃ A ⊆ torusCandidates scale d n, torusFromBoxLabels (n := n) scale A = G := by
  have hBulk : torusBulk G ≤ torusGraph scale d n := fun a b hab => hG hab
  obtain ⟨B, hB, hBulkEq⟩ := torusBulkFromLabels_surj scale (torusBulk G) hBulk
  let M := (ghostMarks G).image (torusRepresentative scale n)
  let A := B.disjSum M
  have hM : M ⊆ boxSites d (scale.side n) := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
    exact torusRepresentative_mem_boxSites scale n u
  have hA : A ⊆ torusCandidates scale d n := by
    intro e he
    cases e with
    | inl e => exact (bulk_mem_boxGhostCandidates e).mpr (hB (by simpa [A] using he))
    | inr a => exact (mark_mem_boxGhostCandidates a).mpr (hM (by simpa [A] using he))
  have hObs : (boxMarkObservation A).map (fundamentalBoxEquiv scale d n).toEmbedding = ghostMarks G := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, hEq⟩ := Finset.mem_map.mp ha
      have hxM : x.val ∈ M := by simpa [A] using (mem_boxMarkObservation A x).mp hx
      obtain ⟨v,hv,hval⟩ := Finset.mem_image.mp hxM
      have he := congrArg (torusSite scale n) hval
      rw [torusSite_representative] at he
      have hva : v = a := he.trans hEq
      exact hva ▸ hv
    · intro ha
      let x := (fundamentalBoxEquiv scale d n).symm a
      refine Finset.mem_map.mpr ⟨x, (mem_boxMarkObservation A x).mpr ?_,
        (fundamentalBoxEquiv scale d n).apply_symm_apply a⟩
      have hxM : x.val ∈ M := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      simpa [A] using hxM
  refine ⟨A, hA, ?_⟩
  rw [torusFromBoxLabels, hObs, show A.toLeft = B from Finset.toLeft_disjSum, hBulkEq]
  exact setGhostMarks_bulk_marks G

private theorem sum_torusBoxLabel_weights {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (f : SimpleGraph (Option (TorusSite scale d n)) → ℝ) :
    (∑ A ∈ (torusCandidates scale d n).powerset,
      labelledProductWeight (fun B => labelledForest (boxGhostEndpoint id) (↑B : Set (BoxGhostLabel d)))
        (boxGhostConstantWeight β h) A * f (torusFromBoxLabels (n := n) scale A)) =
      ∑ G, torusForestWeight scale d n β h G * f G := by
  classical
  let H (G : SimpleGraph (Option (TorusSite scale d n))) : Prop := G ≤ markedTorusGraph scale d n
  calc
    _ = ∑ G ∈ Finset.univ.filter H, torusForestWeight scale d n β h G * f G := by
      apply Finset.sum_bij (fun A _ => torusFromBoxLabels (n := n) scale A)
      · intro A hA
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, torusFromBoxLabels_le scale (Finset.mem_powerset.mp hA)⟩
      · intro A hA B hB he
        exact torusFromBoxLabels_inj scale (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) he
      · intro G hG
        obtain ⟨A, hA, rfl⟩ := torusFromBoxLabels_surj scale G (Finset.mem_filter.mp hG).2
        exact ⟨A, Finset.mem_powerset.mpr hA, rfl⟩
      · intro A hA
        rw [torusBoxLabel_weight scale hβ hh (Finset.mem_powerset.mp hA)]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro G _
      by_cases hG : H G
      · rw [if_pos (show G ≤ markedTorusGraph scale d n from hG)]
      · have hn : ¬G ≤ markedTorusGraph scale d n := hG
        have hz : torusForestWeight scale d n β h G = 0 := by simp [torusForestWeight, hn]
        simp [hG, hz]

/-- The torus mark law transported back to the fundamental box is exactly the
law of the original site labels in the concrete boundary model. -/
theorem boxGhostMarkMass_torus_eq {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (X : Finset (BoxSite d (scale.side n))) :
    boxGhostMarkMass (scale.side n) id (torusBoxEdges scale d n) (boxGhostConstantWeight β h) X =
      torusMarkMass scale d n β h (X.map (fundamentalBoxEquiv scale d n).toEmbedding) := by
  classical
  have hZ := sum_torusBoxLabel_weights (d := d) (n := n) scale hβ hh (fun _ => 1)
  simp only [mul_one] at hZ
  unfold boxGhostMarkMass weightedObservationMass torusMarkMass torusProbability torusPartition
  rw [hZ, Finset.sum_filter]
  congr 1
  let f (G : SimpleGraph (Option (TorusSite scale d n))) : ℝ :=
    if ghostMarks G = X.map (fundamentalBoxEquiv scale d n).toEmbedding then 1 else 0
  calc
    _ = ∑ A ∈ (torusCandidates scale d n).powerset,
      labelledProductWeight (fun B => labelledForest (boxGhostEndpoint id) (↑B : Set (BoxGhostLabel d)))
        (boxGhostConstantWeight β h) A * f (torusFromBoxLabels (n := n) scale A) := by
      apply Finset.sum_congr rfl
      intro A _
      simp only [f, torusFromBoxLabels, ghostMarks_setGhostMarks, Finset.map_inj]
      split_ifs <;> simp
    _ = ∑ G, torusForestWeight scale d n β h G * f G := sum_torusBoxLabel_weights scale hβ hh f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro G _
      dsimp [f]
      split_ifs <;> simp

/-- Relabelling a finite set of mark sites preserves the strong Rayleigh property. -/
theorem stronglyRayleigh_pullback {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) {mass : Finset Y → ℝ}
    (h : StronglyRayleigh mass) : StronglyRayleigh (fun A => mass (e.finsetCongr A)) := by
  intro z hz
  let w (y : Y) := z (e.symm y)
  have hPoly : markGeneratingPolynomial (fun A => mass (e.finsetCongr A)) z =
      markGeneratingPolynomial mass w := by
    unfold markGeneratingPolynomial
    refine Fintype.sum_equiv e.finsetCongr _ _ ?_
    intro A
    rw [Equiv.finsetCongr_apply, Finset.prod_map]
    simp [w]
  rw [hPoly]
  exact h w (fun y => hz (e.symm y))

/-- The marked torus law expressed in fundamental-box coordinates is strongly Rayleigh. -/
theorem boxGhostMarkMass_torus_stronglyRayleigh {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (S : WeightedForestStarStability) :
    StronglyRayleigh (boxGhostMarkMass (scale.side n) id (torusBoxEdges scale d n)
      (boxGhostConstantWeight β h)) := by
  have hEq : boxGhostMarkMass (scale.side n) id (torusBoxEdges scale d n)
      (boxGhostConstantWeight β h) =
      fun A => torusMarkMass scale d n β h ((fundamentalBoxEquiv scale d n).finsetCongr A) :=
    funext (boxGhostMarkMass_torus_eq scale hβ.le hh.le)
  rw [hEq]
  exact stronglyRayleigh_pullback _ (torusMarkMass_stronglyRayleigh scale d n β h S hβ hh)

/-- The all-marked observable of the concrete torus model gives the periodic
pattern probability times the fugacity of the occupied test marks. -/
theorem markExpectation_boxGhostMarkMass_torus_allMarked {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    (X : Finset (BoxSite d (scale.side n))) :
    markExpectation (boxGhostMarkMass (scale.side n) id (torusBoxEdges scale d n)
      (boxGhostConstantWeight β h)) (allMarked X) =
      h ^ X.card * periodicPattern scale d β h n (X.image Subtype.val) := by
  let e := fundamentalBoxEquiv scale d n
  have hBox : (↑(X.image Subtype.val) : Set (Lattice d)) ⊆ (↑(boxSites d (scale.side n)) : Set _) := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact x.property
  have hImage : (X.image Subtype.val).image (torusSite scale n) = X.map e.toEmbedding := by
    rw [Finset.image_image, Finset.map_eq_image]
    rfl
  rw [periodicPattern_eq_torusSitePatternProbability scale d n β h _
    ((torusSite_injOn_boxSites scale n).mono hBox), hImage, ← Finset.card_map (s := X) e.toEmbedding,
    ← torusAllMarks_probability scale d n β h hh, ← markExpectation_torus_allMarked]
  unfold markExpectation
  refine Fintype.sum_equiv e.finsetCongr _ _ ?_
  intro A
  rw [Equiv.finsetCongr_apply, boxGhostMarkMass_torus_eq scale hβ hh.le]
  congr 1
  unfold allMarked
  simp [Finset.map_subset_map]

/-- The same torus all-marked identity for lattice labels known to lie in the
fundamental box. -/
theorem markEventWeight_boxGhostMarkMass_torus {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    (S : Finset (Lattice d)) (hS : S ⊆ boxSites d (scale.side n)) :
    markEventWeight (boxGhostMarkMass (scale.side n) id (torusBoxEdges scale d n)
      (boxGhostConstantWeight β h)) (fun A => S ⊆ A.map ⟨Subtype.val, Subtype.val_injective⟩) =
      h ^ S.card * periodicPattern scale d β h n S := by
  let emb : BoxSite d (scale.side n) ↪ Lattice d := ⟨Subtype.val, Subtype.val_injective⟩
  let lift : (↑S : Set (Lattice d)) ↪ BoxSite d (scale.side n) :=
    ⟨fun a => ⟨a.val, hS a.property⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun x : BoxSite d (scale.side n) => x.val) h)⟩
  let X := S.attach.map lift
  have hX : X.map emb = S := by
    change (S.attach.map lift).map emb = S
    rw [Finset.map_map]
    exact Finset.attach_map_val
  have hCard : X.card = S.card :=
    (Finset.card_map emb).symm.trans (congrArg Finset.card hX)
  have hImage : X.image Subtype.val = S := by
    rw [← hX, Finset.map_eq_image]
    rfl
  have hEvent (A : Finset (BoxSite d (scale.side n))) : S ⊆ A.map emb ↔ X ⊆ A := by
    rw [← hX, Finset.map_subset_map]
  calc
    _ = markExpectation (boxGhostMarkMass (scale.side n) id (torusBoxEdges scale d n)
          (boxGhostConstantWeight β h)) (allMarked X) := by
      unfold markEventWeight markExpectation allMarked
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : X ⊆ A
      · rw [if_pos ((hEvent A).mpr h), if_pos h, mul_one]
      · rw [if_neg ((hEvent A).not.mpr h), if_neg h, mul_zero]
    _ = _ := by
      rw [markExpectation_boxGhostMarkMass_torus_allMarked scale hβ hh, hCard, hImage]

/-- On any translate contained in the box, the torus observation agrees
with the unshifted periodic pattern. -/
theorem markEventWeight_boxGhostMarkMass_torus_translate {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    (a : Lattice d) (U : Finset (Lattice d)) (hU : translatedPattern a U ⊆ boxSites d (scale.side n)) :
    markEventWeight (boxGhostMarkMass (scale.side n) id (torusBoxEdges scale d n)
      (boxGhostConstantWeight β h))
      (fun A => translatedPattern a U ⊆ A.map ⟨Subtype.val, Subtype.val_injective⟩) =
      h ^ U.card * periodicPattern scale d β h n U := by
  rw [markEventWeight_boxGhostMarkMass_torus scale hβ hh _ hU, translatedPattern_card]
  rw [translatedPattern, periodicPattern_translate]

end ArborealGas
