import ArborealGas.BoundaryMarkLaw
import ArborealGas.BoundaryPinCouplings

/-! # Coupling the box laws through the common pinned interior law -/

namespace ArborealGas

open scoped BigOperators

theorem boxGhostMarkMass_pinned_eq_of_same_core {d m : ℕ} {W W' : Type*}
    (c : Lattice d → W) (c' : Lattice d → W')
    (bulk bulk' : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ)
    (hw : ∀ e, 0 < w e)
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (hbulk' : ∀ e ∈ bulk', ∀ a ∈ e, a ∈ boxSites d m)
    (hsep : ∀ a ∈ boxInterior d m, ∀ b, c a = c b → a = b)
    (hsep' : ∀ a ∈ boxInterior d m, ∀ b, c' a = c' b → a = b)
    (hcore : boxGhostCore bulk m = boxGhostCore bulk' m) :
    markObservedConditional (boxGhostMarkMass m c bulk w)
      (fun X => X ∩ boxPinSiteLabels m c = boxPinSiteLabels m c)
      (fun X => X ∩ boxInteriorLabels d m) =
    markObservedConditional (boxGhostMarkMass m c' bulk' w)
      (fun X => X ∩ boxPinSiteLabels m c' = boxPinSiteLabels m c')
      (fun X => X ∩ boxInteriorLabels d m) := by
  funext Y
  rw [boxGhostMarkMass_pinned c bulk w (fun e => (hw e).le),
    boxGhostMarkMass_pinned c' bulk' w (fun e => (hw e).le)]
  rw [pinnedBoxProductMean_eq_core hbulk hsep w (fun e _ => (hw e).ne'),
    pinnedBoxProductMean_eq_core hbulk' hsep' w (fun e _ => (hw e).ne'), hcore]

/-- The prescribed boundary pins themselves form an allowed forest. -/
theorem boxPinLabels_valid {d m : ℕ} {W : Type*} {c : Lattice d → W}
    {bulk : Finset (Sym2 (Lattice d))}
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (hsep : ∀ a ∈ boxInterior d m, ∀ b, c a = c b → a = b) :
    labelledForest (boxGhostEndpoint c) (↑(boxPinLabels m c) : Set (BoxGhostLabel d)) := by
  have hempty : labelledForest (boxCoreEndpoint m) (∅ : Set (BoxGhostLabel d)) := by
    simp [labelledForest, labelledGraph, Set.injOn_empty]
  simpa only [Finset.union_empty] using
    (boxPins_compatible hbulk hsep ∅ (Finset.empty_subset _)).mpr
      ⟨Finset.empty_subset _, by simpa only [Finset.coe_empty] using hempty⟩

set_option maxHeartbeats 800000 in
theorem boxGhostMarkMass_pinWeight_pos {d m : ℕ} {W : Type*} (c : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) (hw : ∀ e, 0 < w e)
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (hsep : ∀ a ∈ boxInterior d m, ∀ b, c a = c b → a = b)
    (D : Finset (BoxSite d m)) (hD : D ⊆ boxPinSiteLabels m c) :
    0 < markPinWeight (boxGhostMarkMass m c bulk w) D D := by
  classical
  let P := boxPinLabels m c
  let V := boxGhostCandidates bulk m
  let good := fun A : Finset (BoxGhostLabel d) => labelledForest (boxGhostEndpoint c) (↑A : Set _)
  have hv : good P := boxPinLabels_valid hbulk hsep
  have hP : P ∈ V.powerset := Finset.mem_powerset.mpr (boxPinLabels_subset_candidates c bulk)
  have hweight : ∀ A, 0 ≤ labelledProductWeight good w A := by
    intro A
    unfold labelledProductWeight
    split
    · exact Finset.prod_nonneg fun e _ => (hw e).le
    · rfl
  have hPweight : 0 < labelledProductWeight good w P := by
    simp only [labelledProductWeight, if_pos hv]
    exact Finset.prod_pos fun e _ => hw e
  have hPobs : boxMarkObservation P ∩ D = D := Finset.inter_eq_right.mpr hD
  unfold markPinWeight boxGhostMarkMass
  rw [markEventWeight_weightedObservationMass]
  apply div_pos _ (boxGhostMarkMass_partition_pos c bulk w (fun e => (hw e).le))
  unfold finiteEventWeight
  dsimp only [Function.comp_apply]
  let f (A : Finset (BoxGhostLabel d)) : ℝ := @ite ℝ (boxMarkObservation A ∩ D = D)
    (Classical.propDecidable _) (labelledProductWeight good w A) 0
  change 0 < ∑ A ∈ V.powerset, f A
  have hfp : 0 < f P := by simpa only [f, if_pos hPobs] using hPweight
  exact hfp.trans_le (Finset.single_le_sum (f := f) (fun A _ => by
    by_cases h : boxMarkObservation A ∩ D = D
    · simpa only [f, if_pos h] using hweight A
    · simp only [f, if_neg h, le_refl]) hP)

/-- After stochastic covering is applied on each side, the two unforced
interior mark laws differ on at most twice the number of boundary sites. -/
theorem boxGhostMarkMass_boundary_coupling (cover : StrongRayleighStochasticCovering)
    {d m : ℕ} {W W' : Type*} (c : Lattice d → W) (c' : Lattice d → W')
    (bulk bulk' : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) (hw : ∀ e, 0 < w e)
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (hbulk' : ∀ e ∈ bulk', ∀ a ∈ e, a ∈ boxSites d m)
    (hsep : ∀ a ∈ boxInterior d m, ∀ b, c a = c b → a = b)
    (hsep' : ∀ a ∈ boxInterior d m, ∀ b, c' a = c' b → a = b)
    (hcore : boxGhostCore bulk m = boxGhostCore bulk' m)
    (hstable : StronglyRayleigh (boxGhostMarkMass m c bulk w))
    (hstable' : StronglyRayleigh (boxGhostMarkMass m c' bulk' w)) :
    Nonempty (FiniteCoupling
      (markObservedConditional (boxGhostMarkMass m c bulk w) (fun _ => True)
        (fun X => X ∩ boxInteriorLabels d m))
      (markObservedConditional (boxGhostMarkMass m c' bulk' w) (fun _ => True)
        (fun X => X ∩ boxInteriorLabels d m))
      (fun A B => (differingMarks A B).card ≤ 2 * (boxBoundary d m).card)) := by
  let I := boxInteriorLabels d m
  obtain ⟨π⟩ := forceMarkPins_interior cover (boxGhostMarkMass m c bulk w)
    (boxGhostMarkMass_nonneg c bulk w (fun e => (hw e).le))
    (boxGhostMarkMass_sum c bulk w (fun e => (hw e).le)) hstable _ I
    (disjoint_boxPinSiteLabels_interior c) (boxGhostMarkMass_pinWeight_pos c bulk w hw hbulk hsep)
  obtain ⟨ρ⟩ := forceMarkPins_interior cover (boxGhostMarkMass m c' bulk' w)
    (boxGhostMarkMass_nonneg c' bulk' w (fun e => (hw e).le))
    (boxGhostMarkMass_sum c' bulk' w (fun e => (hw e).le)) hstable' _ I
    (disjoint_boxPinSiteLabels_interior c') (boxGhostMarkMass_pinWeight_pos c' bulk' w hw hbulk' hsep')
  have heq := boxGhostMarkMass_pinned_eq_of_same_core c c' bulk bulk' w hw hbulk hbulk' hsep hsep' hcore
  change markObservedConditional (boxGhostMarkMass m c bulk w) _ (fun X => X ∩ I) =
    markObservedConditional (boxGhostMarkMass m c' bulk' w) _ (fun X => X ∩ I) at heq
  rw [← heq] at ρ
  refine ⟨(FiniteCoupling.glueBoundaryPins id π ρ).weaken ?_⟩
  intro A B h
  have hsum := Nat.add_le_add (card_boxPinSiteLabels_le (m := m) c)
    (card_boxPinSiteLabels_le (m := m) c')
  exact h.trans (by simpa only [two_mul] using hsum)

end ArborealGas
