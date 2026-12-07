import ArborealGas.Measurability

/-!
# Wired finite-volume Gibbs specification

This is the wired specification on physical forests at finite inverse
temperature. Halberstam and Hutchcroft's wired-augmentation result supplies
the identification of a stationary Gibbs law with this specification.

A finite region is specified by its finite set of lattice edges. Its boundary
condition is read from the forest outside those edges. One can include
isolated vertices in the finite graph without changing this edge law.
-/

namespace ArborealGas

open Classical MeasureTheory
open scoped BigOperators ENNReal Sym2

/-- Occupancy of a single unoriented pair is an edge cylinder. -/
theorem measurableSet_edgeOccupancy {d : ℕ} (e : Sym2 (Lattice d)) :
    MeasurableSet {ω : Configuration d | e ∈ ω.edgeSet} := by
  induction e using Sym2.ind with
  | _ a b =>
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨a, b, rfl⟩

/-- Unoriented pairs of distinct nearest-neighbour lattice sites. -/
def IsLatticeEdge {d : ℕ} (e : Sym2 (Lattice d)) : Prop :=
  ∃ a b, e = s(a, b) ∧ nearestNeighbour a b

/-- Remove the resampled edges, retaining their endpoints as vertices. -/
def exteriorConfiguration {d : ℕ} (E : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) : Configuration d :=
  ω.deleteEdges (↑E : Set (Sym2 (Lattice d)))

/-- The class of a vertex in the wired exterior. `none` represents the
common class of all infinite exterior components. -/
noncomputable def wiredExteriorClass {d : ℕ} (E : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) (a : Lattice d) : Option (Set (Lattice d)) :=
  if (tree (exteriorConfiguration E ω) a).Infinite then none
  else some (tree (exteriorConfiguration E ω) a)

theorem wiredExteriorClass_eq_iff {d : ℕ} (E : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) (a b : Lattice d) :
    wiredExteriorClass E ω a = wiredExteriorClass E ω b ↔
      tree (exteriorConfiguration E ω) a = tree (exteriorConfiguration E ω) b ∨
        ((tree (exteriorConfiguration E ω) a).Infinite ∧
         (tree (exteriorConfiguration E ω) b).Infinite) := by
  classical
  unfold wiredExteriorClass
  by_cases ha : (tree (exteriorConfiguration E ω) a).Infinite
  · by_cases hb : (tree (exteriorConfiguration E ω) b).Infinite
    · simp [ha, hb]
    · simpa [ha, hb] using (fun h : tree (exteriorConfiguration E ω) a =
        tree (exteriorConfiguration E ω) b => hb (h ▸ ha))
  · by_cases hb : (tree (exteriorConfiguration E ω) b).Infinite
    · simpa [ha, hb] using (fun h : tree (exteriorConfiguration E ω) a =
        tree (exteriorConfiguration E ω) b => ha (h.symm ▸ hb))
    · simp [ha, hb]

/-- Images of the chosen interior edges in the graph of wired classes.
Edges keep their separate labels until loop and parallel-edge checks. -/
noncomputable def wiredEdgeImage {d : ℕ} (E : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) (e : Sym2 (Lattice d)) : Sym2 (Option (Set (Lattice d))) :=
  e.map (wiredExteriorClass E ω)

/-- A set of chosen edges is allowed if it is a forest after wiring.
The loop and injectivity conditions ensure that converting to a simple
quotient graph does not silently discard cycles of length one or two. -/
def wiredAdmissible {d : ℕ} (E B : Finset (Sym2 (Lattice d))) (ω : Configuration d) : Prop :=
  (∀ e ∈ B, ¬ (wiredEdgeImage E ω e).IsDiag) ∧
  (↑B : Set (Sym2 (Lattice d))).InjOn (wiredEdgeImage E ω) ∧
  (SimpleGraph.fromEdgeSet (wiredEdgeImage E ω '' (↑B : Set (Sym2 (Lattice d))))).IsAcyclic

theorem wiredAdmissible_empty {d : ℕ} (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    wiredAdmissible E ∅ ω := by
  simp [wiredAdmissible, Set.injOn_empty]

/-- Unnormalized conditional weight of a chosen edge subset. -/
noncomputable def wiredWeight {d : ℕ} (β : ℝ) (E B : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) : ℝ :=
  if wiredAdmissible E B ω then β ^ B.card else 0

theorem wiredWeight_nonneg {d : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (E B : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    0 ≤ wiredWeight β E B ω := by
  unfold wiredWeight
  split <;> positivity

/-- Conditional partition function for the resampled edges. -/
noncomputable def wiredPartition {d : ℕ} (β : ℝ) (E : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) : ℝ :=
  ∑ B ∈ E.powerset, wiredWeight β E B ω

theorem wiredPartition_pos {d : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    0 < wiredPartition β E ω := by
  classical
  have h :=
    Finset.single_le_sum (f := fun B => wiredWeight β E B ω)
      (fun B _ => wiredWeight_nonneg β hβ E B ω)
      (Finset.mem_powerset.mpr (Finset.empty_subset E))
  change wiredWeight β E ∅ ω ≤ wiredPartition β E ω at h
  have h₁ : wiredWeight β E ∅ ω = 1 := by simp [wiredWeight, wiredAdmissible_empty]
  rw [h₁] at h
  exact zero_lt_one.trans_le h

/-- Conditional mass of one interior configuration. Only subsets of `E`
are possible. -/
noncomputable def wiredLocalProbability {d : ℕ} (β : ℝ)
    (E B : Finset (Sym2 (Lattice d))) (ω : Configuration d) : ℝ≥0∞ :=
  if B ⊆ E then ENNReal.ofReal (wiredWeight β E B ω / wiredPartition β E ω) else 0

theorem sum_wiredLocalProbability {d : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    (∑ B ∈ E.powerset, wiredLocalProbability β E B ω) = 1 := by
  classical
  have hZ := wiredPartition_pos β hβ E ω
  calc
    (∑ B ∈ E.powerset, wiredLocalProbability β E B ω)
        = ∑ B ∈ E.powerset, ENNReal.ofReal (wiredWeight β E B ω / wiredPartition β E ω) := by
          apply Finset.sum_congr rfl
          intro B hB
          simp [wiredLocalProbability, Finset.mem_powerset.mp hB]
    _ = ENNReal.ofReal (wiredPartition β E ω / wiredPartition β E ω) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ =>
            div_nonneg (wiredWeight_nonneg β hβ E B ω) hZ.le), ← Finset.sum_div]
          rfl
    _ = 1 := by rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- The sub-σ-algebra generated by individual occupied-edge tests outside
the edges being resampled. -/
def exteriorMeasurableSpace {d : ℕ} (E : Finset (Sym2 (Lattice d))) :
    MeasurableSpace (Configuration d) :=
  .generateFrom {S | ∃ e : Sym2 (Lattice d), e ∉ E ∧
    S = {ω : Configuration d | e ∈ ω.edgeSet}}

theorem exteriorMeasurableSpace_le {d : ℕ} (E : Finset (Sym2 (Lattice d))) :
    exteriorMeasurableSpace E ≤ (inferInstance : MeasurableSpace (Configuration d)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨e, _, rfl⟩
  exact measurableSet_edgeOccupancy e

/-- Deleting the interior edges makes the exterior forest measurable
with respect to the exterior cylinders alone. -/
theorem measurable_exteriorConfiguration {d : ℕ} (E : Finset (Sym2 (Lattice d))) :
    Measurable[exteriorMeasurableSpace E] (exteriorConfiguration E) := by
  refine @measurable_generateFrom (Configuration d) (Configuration d) (exteriorMeasurableSpace E)
    {s | ∃ a b : Lattice d, s = {ω : Configuration d | ω.Adj a b}} (exteriorConfiguration E) ?_
  rintro _ ⟨a, b, rfl⟩
  change MeasurableSet[exteriorMeasurableSpace E]
    {ω : Configuration d | (exteriorConfiguration E ω).Adj a b}
  by_cases h : s(a, b) ∈ E
  · have hempty : {ω : Configuration d | (exteriorConfiguration E ω).Adj a b} = ∅ := by
      ext ω
      simp [exteriorConfiguration, h]
    rw [hempty]
    exact @MeasurableSet.empty (Configuration d) (exteriorMeasurableSpace E)
  · have hcyl : {ω : Configuration d | (exteriorConfiguration E ω).Adj a b} =
        {ω : Configuration d | s(a, b) ∈ ω.edgeSet} := by
      ext ω
      simp [exteriorConfiguration, h, SimpleGraph.mem_edgeSet]
    rw [hcyl]
    exact MeasurableSpace.measurableSet_generateFrom ⟨s(a, b), h, rfl⟩

theorem measurableSet_wiredExteriorClass_eq {d : ℕ} (E : Finset (Sym2 (Lattice d)))
    (a b : Lattice d) :
    MeasurableSet[exteriorMeasurableSpace E]
      {ω : Configuration d | wiredExteriorClass E ω a = wiredExteriorClass E ω b} := by
  simp_rw [wiredExteriorClass_eq_iff, tree_eq_iff_reachable]
  change MeasurableSet[exteriorMeasurableSpace E]
    (exteriorConfiguration E ⁻¹'
      ({ω : Configuration d | ω.Reachable a b} ∪ (percolatesAt a ∩ percolatesAt b)))
  exact measurable_exteriorConfiguration E
    ((measurableSet_reachable a b).union
      ((measurableSet_percolatesAt a).inter (measurableSet_percolatesAt b)))

/-- The interior occupied set is exactly `B`. -/
def interiorConfigurationEvent {d : ℕ} (E B : Finset (Sym2 (Lattice d))) :
    Set (Configuration d) :=
  {ω | ω.edgeSet ∩ (↑E : Set (Sym2 (Lattice d))) = (↑B : Set (Sym2 (Lattice d)))}

/-- The finite-β wired arboreal-gas DLR predicate in integrated form. Test
each proposed finite interior configuration against every event in the
exterior σ-algebra. Both the forest support and normalization as a
probability law are part of the predicate. -/
def IsWiredGibbs {d : ℕ} (β : ℝ) (μ : Measure (Configuration d)) : Prop :=
  0 < β ∧ IsProbabilityMeasure μ ∧ (∀ᵐ ω ∂μ, IsLatticeForest ω) ∧
    ∀ (E : Finset (Sym2 (Lattice d))), (∀ e ∈ E, IsLatticeEdge e) →
      ∀ (B : Finset (Sym2 (Lattice d))), B ⊆ E →
        ∀ (A : Set (Configuration d)),
          MeasurableSet[exteriorMeasurableSpace E] A →
          μ (A ∩ interiorConfigurationEvent E B) =
            ∫⁻ ω in A, wiredLocalProbability β E B ω ∂μ

/-- For two admissible configurations, their local masses have the
ratio dictated by the number of extra occupied edges. -/
theorem wiredLocalProbability_eq_mul {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {E B B' : Finset (Sym2 (Lattice d))} (hB : B ⊆ E) (hB' : B' ⊆ E)
    {ω : Configuration d} (hAdm : wiredAdmissible E B ω) (hAdm' : wiredAdmissible E B' ω)
    {k : ℕ} (hCard : B.card = B'.card + k) :
    wiredLocalProbability β E B ω = ENNReal.ofReal (β ^ k) *
      wiredLocalProbability β E B' ω := by
  simp only [wiredLocalProbability, hB, hB', if_true, wiredWeight, hAdm, hAdm']
  rw [hCard, pow_add, mul_comm (β ^ B'.card) (β ^ k), mul_div_assoc, ENNReal.ofReal_mul]
  exact pow_nonneg hβ _

/-- Integrated local odds for any exterior event on which both
replacements are admissible. -/
theorem IsWiredGibbs.local_odds {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) {E B B' : Finset (Sym2 (Lattice d))}
    (hE : ∀ e ∈ E, IsLatticeEdge e) (hB : B ⊆ E) (hB' : B' ⊆ E)
    {A : Set (Configuration d)} (hA : MeasurableSet[exteriorMeasurableSpace E] A)
    (hAadm : ∀ ω ∈ A, wiredAdmissible E B ω ∧ wiredAdmissible E B' ω)
    {k : ℕ} (hCard : B.card = B'.card + k) :
    μ (A ∩ interiorConfigurationEvent E B) =
      ENNReal.ofReal (β ^ k) * μ (A ∩ interiorConfigurationEvent E B') := by
  rcases hG with ⟨hβ, _, _, hlaw⟩
  rw [hlaw E hE B hB A hA, hlaw E hE B' hB' A hA]
  have heq : (fun ω => wiredLocalProbability β E B ω) =ᵐ[μ.restrict A]
      fun ω => ENNReal.ofReal (β ^ k) * wiredLocalProbability β E B' ω := by
    filter_upwards [ae_restrict_mem (exteriorMeasurableSpace_le E A hA)] with ω hω
    exact wiredLocalProbability_eq_mul hβ.le hB hB' (hAadm ω hω).1 (hAadm ω hω).2 hCard
  rw [lintegral_congr_ae heq, lintegral_const_mul']
  exact ENNReal.ofReal_ne_top

end ArborealGas
