import ArborealGas.BoundaryPinContraction
import ArborealGas.StochasticCovering

/-! # The observed mark laws of the two boundary models -/

namespace ArborealGas

open scoped BigOperators

noncomputable def weightedObservationMass {A B : Type*} [DecidableEq B]
    (samples : Finset A) (weight : A → ℝ) (observe : A → B) (b : B) : ℝ :=
  (∑ a ∈ samples, if observe a = b then weight a else 0) / (∑ a ∈ samples, weight a)

noncomputable def finiteEventWeight {A : Type*} (samples : Finset A) (weight : A → ℝ)
    (event : A → Prop) : ℝ := by
  classical
  exact ∑ a ∈ samples, if event a then weight a else 0

theorem weightedObservationMass_nonneg {A B : Type*} [DecidableEq B]
    (samples : Finset A) (w : A → ℝ) (f : A → B) (hw : ∀ a ∈ samples, 0 ≤ w a) (b : B) :
    0 ≤ weightedObservationMass samples w f b := by
  unfold weightedObservationMass
  apply div_nonneg _ (Finset.sum_nonneg hw)
  exact Finset.sum_nonneg fun a ha => by split <;> simp [hw a ha]

theorem markEventWeight_weightedObservationMass {A V : Type*} [Fintype V] [DecidableEq V]
    (samples : Finset A) (w : A → ℝ) (f : A → Finset V) (event : Finset V → Prop) :
    markEventWeight (weightedObservationMass samples w f) event =
      finiteEventWeight samples w (event ∘ f) / (∑ a ∈ samples, w a) := by
  classical
  let den := ∑ a ∈ samples, w a
  unfold markEventWeight finiteEventWeight
  rw [Finset.sum_div]
  calc
    _ = ∑ X, ∑ a ∈ samples, (if event X ∧ f a = X then w a else 0) / den := by
      apply Finset.sum_congr rfl
      intro X _
      by_cases hx : event X
      · simp only [if_pos hx, weightedObservationMass, den, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        by_cases he : f a = X <;> simp [hx, he]
      · simp [hx]
    _ = ∑ a ∈ samples, ∑ X, (if event X ∧ f a = X then w a else 0) / den := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      have heq (X : Finset V) : (if event X ∧ f a = X then w a else 0) =
          if f a = X then (if event (f a) then w a else 0) else 0 := by
        by_cases h : f a = X
        · subst X
          by_cases ho : event (f a) <;> simp [ho]
        · simp [h]
      calc
        _ = ∑ X, (if f a = X then (if event (f a) then w a else 0) else 0) / den := by
          apply Finset.sum_congr rfl
          intro X _
          exact congrArg (fun x : ℝ => x / den) (heq X)
        _ = (if event (f a) then w a else 0) / den := by
          rw [← Finset.sum_div]
          simp [Finset.sum_ite_eq', Finset.mem_univ]
        _ = _ := by
          by_cases h : event (f a) <;> simp [Function.comp_apply, den, h]

theorem weightedObservationMass_sum {A V : Type*} [Fintype V] [DecidableEq V]
    (samples : Finset A) (w : A → ℝ) (f : A → Finset V) (hZ : (∑ a ∈ samples, w a) ≠ 0) :
    ∑ X, weightedObservationMass samples w f X = 1 := by
  have h := markEventWeight_weightedObservationMass samples w f (fun _ => True)
  simpa [markEventWeight, finiteEventWeight, Function.comp_apply, hZ] using h

theorem markObservedConditional_weightedObservationMass {A V : Type*} [Fintype V] [DecidableEq V]
    (samples : Finset A) (w : A → ℝ) (f : A → Finset V) (hZ : (∑ a ∈ samples, w a) ≠ 0)
    (event : Finset V → Prop) (obs : Finset V → Finset V) (Y : Finset V) :
    markObservedConditional (weightedObservationMass samples w f) event obs Y =
      finiteEventWeight samples w (fun A => event (f A) ∧ obs (f A) = Y) /
      finiteEventWeight samples w (fun A => event (f A)) := by
  unfold markObservedConditional
  rw [markEventWeight_weightedObservationMass, markEventWeight_weightedObservationMass]
  exact div_div_div_cancel_right₀ hZ _ _

abbrev BoxSite (d m : ℕ) := {x : Lattice d // x ∈ boxSites d m}

/-- Observe the occupied site labels in a set of labelled edges. -/
def boxMarkObservation {d m : ℕ} (A : Finset (BoxGhostLabel d)) : Finset (BoxSite d m) :=
  Finset.univ.filter fun a => Sum.inr a.val ∈ A

def boxInteriorLabels (d m : ℕ) : Finset (BoxSite d m) :=
  Finset.univ.filter fun a => a.val ∈ boxInterior d m

noncomputable def boxPinSiteLabels {d : ℕ} {W : Type*} (m : ℕ) (cls : Lattice d → W) :
    Finset (BoxSite d m) :=
  boxMarkObservation (boxPinLabels m cls)

@[simp] theorem mem_boxMarkObservation {d m : ℕ} (A : Finset (BoxGhostLabel d)) (a : BoxSite d m) :
    a ∈ boxMarkObservation A ↔ Sum.inr a.val ∈ A := by
  simp [boxMarkObservation]

@[simp] theorem mem_boxInteriorLabels {d m : ℕ} (a : BoxSite d m) :
    a ∈ boxInteriorLabels d m ↔ a.val ∈ boxInterior d m := by
  simp [boxInteriorLabels]

theorem card_boxPinSiteLabels_le {d m : ℕ} {W : Type*} (cls : Lattice d → W) :
    (boxPinSiteLabels m cls).card ≤ (boxBoundary d m).card := by
  refine (Finset.card_le_card_of_injOn (fun a : BoxSite d m => Sum.inr a.val)
    (fun _ ha => (mem_boxMarkObservation _ _).mp ha) ?_).trans (card_boxPinLabels_le_boundary cls)
  exact fun a _ b _ heq => Subtype.ext (Sum.inr.inj heq)

theorem disjoint_boxPinSiteLabels_interior {d m : ℕ} {W : Type*} (cls : Lattice d → W) :
    Disjoint (boxPinSiteLabels m cls) (boxInteriorLabels d m) := by
  apply Finset.disjoint_left.mpr
  intro a hpin hint
  exact Finset.disjoint_left.mp (boxPinLabels_disjoint_core cls ∅)
    ((mem_boxMarkObservation _ _).mp hpin) ((mark_mem_boxGhostCore _).mpr ((mem_boxInteriorLabels _).mp hint))

theorem boxMarkObservation_contains_pins {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (A : Finset (BoxGhostLabel d)) :
    boxMarkObservation A ∩ boxPinSiteLabels m cls = boxPinSiteLabels m cls ↔
      boxPinLabels m cls ⊆ A := by
  rw [Finset.inter_eq_right]
  constructor
  · intro h e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, ha, hp, _⟩ := boxPinLabel_spec hv
    let x : BoxSite d m := ⟨a, (Finset.mem_sdiff.mp ha).1⟩
    have he' : Sum.inr a ∈ boxPinLabels m cls := hp ▸ he
    have hx : x ∈ boxPinSiteLabels m cls := (mem_boxMarkObservation _ _).mpr he'
    exact hp.symm ▸ (mem_boxMarkObservation _ _).mp (h hx)
  · intro h a ha
    exact (mem_boxMarkObservation _ _).mpr (h ((mem_boxMarkObservation _ _).mp ha))

theorem boxMarkObservation_sdiff_pins {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (A : Finset (BoxGhostLabel d)) :
    boxMarkObservation (A \ boxPinLabels m cls) ∩ boxInteriorLabels d m =
      boxMarkObservation A ∩ boxInteriorLabels d m := by
  ext a
  simp only [Finset.mem_inter, mem_boxMarkObservation, mem_boxInteriorLabels, Finset.mem_sdiff]
  constructor
  · exact fun ⟨⟨ha,_⟩,hi⟩ => ⟨ha,hi⟩
  · exact fun ⟨ha,hi⟩ => ⟨⟨ha, fun hp => Finset.disjoint_left.mp (boxPinLabels_disjoint_core cls ∅)
      hp ((mark_mem_boxGhostCore _).mpr hi)⟩, hi⟩

/-- The finite marked forest law after observing the labelled ghost edges. -/
noncomputable def boxGhostMarkMass {d : ℕ} {W : Type*} (m : ℕ) (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) : Finset (BoxSite d m) → ℝ :=
  weightedObservationMass (boxGhostCandidates bulk m).powerset
    (labelledProductWeight (fun A => labelledForest (boxGhostEndpoint cls) (↑A : Set (BoxGhostLabel d))) w)
    boxMarkObservation

private theorem labelWeight_empty {d : ℕ} {W : Type*} (cls : Lattice d → W) :
    labelledForest (boxGhostEndpoint cls) (∅ : Set (BoxGhostLabel d)) := by
  simp [labelledForest, labelledGraph, Set.injOn_empty]

theorem boxGhostMarkMass_partition_pos {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) (hw : ∀ e, 0 ≤ w e) :
    0 < hereditaryPartition (fun A => labelledForest (boxGhostEndpoint cls) (↑A : Set (BoxGhostLabel d)))
      w (boxGhostCandidates bulk m) := by
  refine zero_lt_one.trans_le (hereditaryPartition_one_le _ w hw _ ?_)
  simpa only [Finset.coe_empty] using labelWeight_empty cls

theorem boxGhostMarkMass_nonneg {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) (hw : ∀ e, 0 ≤ w e)
    (X : Finset (BoxSite d m)) : 0 ≤ boxGhostMarkMass m cls bulk w X := by
  apply weightedObservationMass_nonneg
  intro A _
  unfold labelledProductWeight
  split
  · exact Finset.prod_nonneg fun e _ => hw e
  · rfl

theorem boxGhostMarkMass_sum {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∑ X, boxGhostMarkMass m cls bulk w X = 1 := by
  exact weightedObservationMass_sum _ _ _ (boxGhostMarkMass_partition_pos cls bulk w hw).ne'

/-- The conditional mark law is a ratio of the exact weights of the pinned
labelled configurations. -/
theorem boxGhostMarkMass_pinned {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) (hw : ∀ e, 0 ≤ w e)
    (Y : Finset (BoxSite d m)) :
    let V := boxGhostCandidates bulk m
    let P := boxPinLabels m cls
    let valid := fun A : Finset (BoxGhostLabel d) => labelledForest (boxGhostEndpoint cls) (↑A : Set _)
    markObservedConditional (boxGhostMarkMass m cls bulk w)
      (fun X => X ∩ boxPinSiteLabels m cls = boxPinSiteLabels m cls)
      (fun X => X ∩ boxInteriorLabels d m) Y =
      pinnedProductSum valid w V P
        (fun A => if boxMarkObservation A ∩ boxInteriorLabels d m = Y then 1 else 0) /
      pinnedProductSum valid w V P (fun _ => 1) := by
  classical
  dsimp only
  unfold boxGhostMarkMass
  let valid := fun A : Finset (BoxGhostLabel d) => labelledForest (boxGhostEndpoint cls) (↑A : Set _)
  have hZ : (∑ A ∈ (boxGhostCandidates bulk m).powerset, labelledProductWeight valid w A) ≠ 0 :=
    (boxGhostMarkMass_partition_pos cls bulk w hw).ne'
  rw [markObservedConditional_weightedObservationMass _ _ _ hZ]
  congr 1 <;> unfold finiteEventWeight pinnedProductSum <;> apply Finset.sum_congr rfl <;> intro A _
  · simp only [boxMarkObservation_contains_pins, boxMarkObservation_sdiff_pins]
    by_cases ha : boxPinLabels m cls ⊆ A <;>
      by_cases hy : boxMarkObservation A ∩ boxInteriorLabels d m = Y <;> simp [valid,ha,hy]
  · simp only [boxMarkObservation_contains_pins]
    by_cases ha : boxPinLabels m cls ⊆ A <;> simp [valid,ha]

end ArborealGas
