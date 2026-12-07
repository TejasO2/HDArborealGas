import ArborealGas.BoundaryPinnedLaw
import ArborealGas.FiniteLabelledQuotient

/-! # The finite spatial discrepancy estimate -/

namespace ArborealGas

open scoped BigOperators Sym2

def boxSiteEmbedding (d m : ℕ) : BoxSite d m ↪ Lattice d :=
  ⟨Subtype.val, Subtype.val_injective⟩

def boxMarkSites {d m : ℕ} (A : Finset (BoxSite d m)) : Finset (Lattice d) :=
  A.map (boxSiteEmbedding d m)

theorem card_differing_boxMarkSites_le {d m : ℕ} (A B : Finset (BoxSite d m)) :
    (differingMarks (boxMarkSites A) (boxMarkSites B)).card ≤ (differingMarks A B).card := by
  calc
    _ ≤ (boxMarkSites (differingMarks A B)).card := Finset.card_le_card (by
      intro a ha
      simp only [differingMarks, Finset.mem_union, Finset.mem_sdiff] at ha
      rcases ha with ⟨ha,hn⟩ | ⟨hb,hn⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
        exact Finset.mem_map_of_mem _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨hx, fun hb => hn (Finset.mem_map_of_mem _ hb)⟩))
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
        exact Finset.mem_map_of_mem _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨hx, fun ha => hn (Finset.mem_map_of_mem _ ha)⟩)))
    _ = _ := Finset.card_map _

theorem subset_boxMarkSites_inter_interior {d m : ℕ} (U : Finset (Lattice d))
    (hU : U ⊆ boxInterior d m) (A : Finset (BoxSite d m)) :
    U ⊆ boxMarkSites (A ∩ boxInteriorLabels d m) ↔ U ⊆ boxMarkSites A := by
  constructor
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (h ha)
    exact Finset.mem_map_of_mem _ (Finset.mem_inter.mp hx).1
  · intro h a ha
    obtain ⟨x,hx,hx'⟩ := Finset.mem_map.mp (h ha)
    have hxval : x.val = a := hx'
    have hi : x.val ∈ boxInterior d m := by rw [hxval]; exact hU ha
    exact Finset.mem_map.mpr ⟨x, Finset.mem_inter.mpr ⟨hx,(mem_boxInteriorLabels _).mpr hi⟩,hx'⟩

theorem markObservedConditional_true_eq_weightedObservationMass {V : Type*}
    [Fintype V] [DecidableEq V] (m : Finset V → ℝ) (observe : Finset V → Finset V) :
    markObservedConditional m (fun _ => True) observe =
      weightedObservationMass Finset.univ m observe := by
  classical
  funext A
  unfold markObservedConditional weightedObservationMass markEventWeight
  simp only [true_and, if_true]

theorem weightedMarked_projected_interior {d m : ℕ} (p : Finset (BoxSite d m) → ℝ)
    (hp : ∑ A, p A = 1) (U : Finset (Lattice d)) (hU : U ⊆ boxInterior d m) :
    weightedMarked Finset.univ (markObservedConditional p (fun _ => True)
      (fun A => A ∩ boxInteriorLabels d m)) boxMarkSites U =
      markEventWeight p (fun A => U ⊆ boxMarkSites A) := by
  classical
  let obs := fun A : Finset (BoxSite d m) => A ∩ boxInteriorLabels d m
  let event := fun A : Finset (BoxSite d m) => U ⊆ boxMarkSites A
  have hweight (q : Finset (BoxSite d m) → ℝ) :
      weightedMarked Finset.univ q boxMarkSites U = markEventWeight q event := by
    unfold weightedMarked allMarked markEventWeight
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : U ⊆ boxMarkSites A <;> simp [event,h]
  rw [hweight, markObservedConditional_true_eq_weightedObservationMass,
    markEventWeight_weightedObservationMass]
  unfold finiteEventWeight markEventWeight
  rw [hp, div_one]
  apply Finset.sum_congr rfl
  intro A _
  dsimp only [Function.comp_apply]
  have hobs := subset_boxMarkSites_inter_interior U hU A
  by_cases h : U ⊆ boxMarkSites A
  · rw [if_pos (hobs.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hobs.mp h')), if_neg h]

/-- The actual wired and periodic labelled models admit an interior-mark
coupling with at most twice the boundary size discrepant labels. -/
theorem wiredTorusBoundaryMarkCoupling (cover : StrongRayleighStochasticCovering)
    (scale : TorusScale) {d : ℕ} (n : ℕ) {ω : Configuration d} (hω : IsLatticeForest ω)
    (w : BoxGhostLabel d → ℝ) (hw : ∀ e, 0 < w e)
    (hstable : StronglyRayleigh (boxGhostMarkMass (scale.side n)
      (wiredExteriorClass (boxEdges d (scale.side n)) ω) (boxEdges d (scale.side n)) w))
    (hstable' : StronglyRayleigh (boxGhostMarkMass (scale.side n) id (torusBoxEdges scale d n) w)) :
    let m := scale.side n
    let I := boxInteriorLabels d m
    let wired := boxGhostMarkMass m (wiredExteriorClass (boxEdges d m) ω) (boxEdges d m) w
    let periodic := boxGhostMarkMass m id (torusBoxEdges scale d n) w
    Nonempty (FiniteCoupling
      (markObservedConditional wired (fun _ => True) (fun X => X ∩ I))
      (markObservedConditional periodic (fun _ => True) (fun X => X ∩ I))
      (fun A B => (differingMarks A B).card ≤ 2 * (boxBoundary d m).card)) := by
  dsimp only
  refine boxGhostMarkMass_boundary_coupling cover _ id _ _ w hw
    (fun _ he _ ha => boxEdges_endpoints_in_boxSites he ha) ?_ ?_ (fun _ _ _ h => h)
    (boxGhostCore_eq_torus scale d n) hstable hstable'
  · intro e he a ha
    induction e using Sym2.ind with
    | _ u v =>
      have h := (mem_torusBoxEdges scale n).mp he
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact h.1
      · exact h.2.1
  · exact fun _ ha _ h => (wiredExteriorClass_eq_iff_of_mem_boxInterior hω ha).mp h

/-- Convert the label discrepancy bound to the manuscript's bound on all
translated pattern probabilities, using the scaled all-mark events. -/
theorem fixedFieldBoundarySpatialEstimate {d m : ℕ}
    (m₁ m₂ : Finset (BoxSite d m) → ℝ) (ht₁ : ∑ A, m₁ A = 1) (ht₂ : ∑ A, m₂ A = 1)
    (π : FiniteCoupling
      (markObservedConditional m₁ (fun _ => True) (fun X => X ∩ boxInteriorLabels d m))
      (markObservedConditional m₂ (fun _ => True) (fun X => X ∩ boxInteriorLabels d m))
      (fun A B => (differingMarks A B).card ≤ 2 * (boxBoundary d m).card))
    (J U : Finset (Lattice d)) (hJ : ∀ a ∈ J, translatedPattern a U ⊆ boxInterior d m)
    {h : ℝ} (hh : 0 < h) (q p : Lattice d → ℝ)
    (hq : ∀ a ∈ J, markEventWeight m₁ (fun M => translatedPattern a U ⊆ boxMarkSites M) = h ^ U.card * q a)
    (hp : ∀ a ∈ J, markEventWeight m₂ (fun M => translatedPattern a U ⊆ boxMarkSites M) = h ^ U.card * p a) :
    (∑ a ∈ J, |q a - p a|) ≤ (U.card : ℝ) * (2 * (boxBoundary d m).card : ℕ) / h ^ U.card := by
  refine boundaryFieldEstimate_of_coupling boxMarkSites boxMarkSites _
    (π.weaken (fun A B h => (card_differing_boxMarkSites_le A B).trans h)) ?_ J U hh q p ?_ ?_
  · rw [markObservedConditional_true_eq_weightedObservationMass]
    exact weightedObservationMass_sum _ _ _ (by simp [ht₁])
  · exact fun a ha => (weightedMarked_projected_interior m₁ ht₁ _ (hJ a ha)).trans (hq a ha)
  · exact fun a ha => (weightedMarked_projected_interior m₂ ht₂ _ (hJ a ha)).trans (hp a ha)

end ArborealGas
