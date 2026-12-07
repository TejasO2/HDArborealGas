import ArborealGas.BoundaryFiniteWeights
import ArborealGas.JointMarkPolynomial

/-!
# Stability of the labelled boxed mark law

The weighted star theorem applies on the finite simple quotient.
Parallel bulk labels contribute their summed positive weights.
Parallel ghost labels substitute a positive weighted linear form for
the simple ghost variable, which preserves the upper half-plane.
-/

namespace ArborealGas

open SimpleGraph
open scoped Sym2 BigOperators

private theorem boxedPartition_pos {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ)
    (hw : ∀ e ∈ boxGhostCandidates bulk m, 0 ≤ w e) :
    0 < hereditaryPartition (fun A => labelledForest (boxGhostEndpoint cls) (↑A : Set _))
      w (boxGhostCandidates bulk m) := by
  classical
  have he : labelledForest (boxGhostEndpoint cls) (↑(∅ : Finset (BoxGhostLabel d)) : Set _) := by
    simp [labelledForest, labelledGraph, Set.injOn_empty]
  unfold hereditaryPartition
  apply zero_lt_one.trans_le
  simpa only [he, if_true, Finset.prod_empty] using
    Finset.single_le_sum
      (f := fun A : Finset (BoxGhostLabel d) =>
        if labelledForest (boxGhostEndpoint cls) (↑A : Set _) then ∏ e ∈ A, w e else 0)
      (fun A hA => by
        dsimp only
        split_ifs
        · exact Finset.prod_nonneg (fun e he => hw e (Finset.mem_powerset.mp hA he))
        · rfl)
      (Finset.empty_mem_powerset (boxGhostCandidates bulk m))

set_option maxHeartbeats 1000000 in
private theorem finiteBoxGhostNumerator_ne_zero (starStability : WeightedForestStarStability)
    {d m : ℕ} {W : Type} [DecidableEq W] (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (w : BoxGhostLabel d → ℝ) (hw : ∀ l ∈ boxGhostCandidates bulk m, 0 < w l)
    (z : BoxSite d m → ℂ) (hz : ∀ a, 0 < (z a).im) :
    (∑ G : SimpleGraph (Option (↥(boxQuotientClasses m cls))), by
      classical
      exact if G ≤ finiteBoxGhostHost m cls bulk ∧ G.IsAcyclic then
        ∏ e ∈ G.edgeFinset, parallelEdgeWeight (boxGhostCandidates bulk m) (finiteBoxGhostEndpoint m cls)
          (fun l => (w l : ℂ) * boxLabelArgument z l) e else 0) ≠ (0 : ℂ) := by
  classical
  let H := torusBulk (finiteBoxGhostHost m cls bulk)
  let bw := finiteBoxBulkWeight m cls bulk w
  let y (a : ↥(boxQuotientClasses m cls)) :=
    ∑ l ∈ Finset.univ.filter (fun l : BoxSite d m => boxClassOfSite cls l = a),
      (w (Sum.inr l.val) : ℂ) * z l
  have hn : (∑ G : SimpleGraph (Option (↥(boxQuotientClasses m cls))),
      (ghostForestWeight H bw (fun _ => 1) G : ℂ) * ∏ a ∈ ghostMarks G, y a) ≠ 0 :=
    ghostForestPolynomial_parallel_labels_ne_zero starStability H bw
      (fun _ he => finiteBoxBulkWeight_pos cls bulk w hw he)
      Finset.univ (boxClassOfSite cls)
      (fun a => by
        obtain ⟨l, hl⟩ := boxClassOfSite_surjective cls a
        exact ⟨l, Finset.mem_univ _, hl⟩)
      (fun l => w (Sum.inr l.val)) z
      (fun l _ => hw _ ((mark_mem_boxGhostCandidates l.val).mpr l.property))
      (fun l _ => hz l)
  convert hn using 1
  refine Finset.sum_congr rfl fun G _ => ?_
  change (if G ≤ finiteBoxGhostHost m cls bulk ∧ G.IsAcyclic then
      ∏ e ∈ G.edgeFinset, parallelEdgeWeight (boxGhostCandidates bulk m) (finiteBoxGhostEndpoint m cls)
        (fun l => (w l : ℂ) * boxLabelArgument z l) e else 0) =
    (ghostForestWeight H bw (fun _ => 1) G : ℂ) * ∏ a ∈ ghostMarks G, y a
  rw [le_finiteBoxGhostHost_iff]
  change (if torusBulk G ≤ H ∧ G.IsAcyclic then _ else 0) = _
  by_cases hG : torusBulk G ≤ H ∧ G.IsAcyclic
  · rw [if_pos hG, ghostForestWeight, if_pos hG, prod_ghost_edgeFinset]
    simp only [Finset.prod_const_one, mul_one, Complex.ofReal_prod]
    congr 1
    · exact Finset.prod_congr rfl fun e _ => finiteBoxBulkWeight_complex cls bulk w z e
    · exact Finset.prod_congr rfl fun a _ => finiteBoxGhostWeight_complex cls bulk hbulk w z a
  · rw [if_neg hG, ghostForestWeight, if_neg hG, Complex.ofReal_zero, zero_mul]

/-- Schubr's weighted star theorem also gives stability of the boxed
law that retains the original labels of parallel ghost edges. -/
theorem boxGhostMarkMass_stronglyRayleigh (starStability : WeightedForestStarStability)
    {d m : ℕ} {W : Type} [DecidableEq W] (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (w : BoxGhostLabel d → ℝ) (hw : ∀ l ∈ boxGhostCandidates bulk m, 0 < w l) :
    StronglyRayleigh (boxGhostMarkMass m cls bulk w) := by
  classical
  intro z hz
  rw [boxGhostMarkMass_generating_finite cls bulk hbulk w z]
  exact div_ne_zero (finiteBoxGhostNumerator_ne_zero starStability cls bulk hbulk w hw z hz)
    (Complex.ofReal_ne_zero.mpr (boxedPartition_pos cls bulk w (fun l hl => (hw l hl).le)).ne')

end ArborealGas
