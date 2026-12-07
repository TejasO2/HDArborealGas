import ArborealGas.BoundaryKernel

/-!
# Integrating the wired Gibbs kernel

The event-based Gibbs condition also holds against a nonnegative
exterior-measurable test function. This is equality of two measures on
the exterior σ-algebra.
-/

namespace ArborealGas

open MeasureTheory Set
open scoped ENNReal BigOperators Sym2

/-- Integrating an exterior test against one specified interior state
amounts to multiplying it by that state's local probability. -/
theorem IsWiredGibbs.lintegral_exterior_eq {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    {E B : Finset (Sym2 (Lattice d))}
    (hE : ∀ e ∈ E, IsLatticeEdge e) (hB : B ⊆ E)
    {f : Configuration d → ℝ≥0∞} (hf : Measurable[exteriorMeasurableSpace E] f) :
    (∫⁻ ω in interiorConfigurationEvent E B, f ω ∂μ) =
      ∫⁻ ω, wiredLocalProbability β E B ω * f ω ∂μ := by
  let hσ := exteriorMeasurableSpace_le E
  have hp := measurable_wiredLocalProbability β E B
  have heq : (μ.restrict (interiorConfigurationEvent E B)).trim hσ =
      (μ.trim hσ).withDensity (wiredLocalProbability β E B) := by
    apply @Measure.ext (Configuration d) (exteriorMeasurableSpace E) _ _
    intro A hA
    rw [trim_measurableSet_eq hσ hA, Measure.restrict_apply (hσ A hA),
      withDensity_apply _ hA, restrict_trim hσ μ hA, lintegral_trim hσ hp]
    exact hG.2.2.2 E hE B hB A hA
  rw [← lintegral_trim hσ hf, heq, lintegral_withDensity_eq_lintegral_mul _ hp hf]
  exact lintegral_trim hσ (hp.mul hf)


/-- Replace the chosen interior edges and preserve all exterior edges. -/
def replaceInterior {d : ℕ} (E B : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) : Configuration d :=
  show SimpleGraph (Lattice d) from
    (exteriorConfiguration E ω : SimpleGraph (Lattice d)) ⊔
      SimpleGraph.fromEdgeSet (B : Set (Sym2 (Lattice d)))

theorem measurable_replaceInterior {d : ℕ} (E B : Finset (Sym2 (Lattice d))) :
    Measurable[exteriorMeasurableSpace E] (replaceInterior E B) := by
  refine @measurable_generateFrom (Configuration d) (Configuration d) (exteriorMeasurableSpace E)
    {s | ∃ a b : Lattice d, s = {ω : Configuration d | ω.Adj a b}} (replaceInterior E B) ?_
  rintro _ ⟨a, b, rfl⟩
  change MeasurableSet[exteriorMeasurableSpace E]
    {ω | (replaceInterior E B ω).Adj a b}
  have he : {ω | (replaceInterior E B ω).Adj a b} =
      {ω | (exteriorConfiguration E ω).Adj a b} ∪
        {ω | (SimpleGraph.fromEdgeSet (B : Set (Sym2 (Lattice d)))).Adj a b} := by
    ext ω
    rfl
  rw [he]
  refine (measurable_exteriorConfiguration E (measurableSet_edge a b)).union ?_
  by_cases h : (SimpleGraph.fromEdgeSet (B : Set (Sym2 (Lattice d)))).Adj a b
  · simpa only [h, Set.setOf_true] using @MeasurableSet.univ (Configuration d)
      (exteriorMeasurableSpace E)
  · simpa only [h, Set.setOf_false] using @MeasurableSet.empty (Configuration d)
      (exteriorMeasurableSpace E)

theorem replaceInterior_eq_on_interior {d : ℕ} {E B : Finset (Sym2 (Lattice d))}
    {ω : Configuration d} (hω : ω ∈ interiorConfigurationEvent E B) :
    replaceInterior E B ω = ω := by
  classical
  change ω.edgeSet ∩ (↑E : Set (Sym2 (Lattice d))) = ↑B at hω
  have hB (a b : Lattice d) : s(a,b) ∈ B ↔ ω.Adj a b ∧ s(a,b) ∈ E := by
    rw [← Finset.mem_coe, ← hω]
    exact and_congr (SimpleGraph.mem_edgeSet ω) Iff.rfl
  apply SimpleGraph.ext
  funext a b
  apply propext
  change (ω.deleteEdges (↑E : Set (Sym2 (Lattice d)))).Adj a b ∨
    (SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d)))).Adj a b ↔ ω.Adj a b
  by_cases h : s(a,b) ∈ E
  · rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]
    simp only [Finset.mem_coe, hB, h, true_and, and_true, not_true_eq_false,
      and_false, false_or]
    exact ⟨And.left, fun hadj => ⟨hadj, hadj.ne⟩⟩
  · rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]
    simp only [Finset.mem_coe, hB, h, not_false_eq_true, and_true, and_false, false_and, or_false]


theorem measurableSet_interiorConfigurationEvent {d : ℕ}
    (E B : Finset (Sym2 (Lattice d))) : MeasurableSet (interiorConfigurationEvent E B) := by
  classical
  by_cases hB : B ⊆ E
  · have heq : interiorConfigurationEvent E B =
        ⋂ e : E, if e.val ∈ B then {ω : Configuration d | e.val ∈ ω.edgeSet}
        else {ω : Configuration d | e.val ∈ ω.edgeSet}ᶜ := by
      ext ω
      constructor
      · intro hw
        change ω.edgeSet ∩ (↑E : Set (Sym2 (Lattice d))) = ↑B at hw
        simp only [Set.mem_iInter]
        intro e
        have he := Set.ext_iff.mp hw e.val
        simp only [Set.mem_inter_iff, Finset.mem_coe, e.property, and_true] at he
        split_ifs with hb
        · exact he.mpr hb
        · exact fun h => hb (he.mp h)
      · intro hw
        change ω.edgeSet ∩ (↑E : Set (Sym2 (Lattice d))) = ↑B
        ext e
        simp only [Set.mem_iInter] at hw
        by_cases he : e ∈ E
        · have hh := hw ⟨e, he⟩
          by_cases hem : e ∈ B
          · simp [hem, he] at hh ⊢
            exact hh
          · simp [hem, he] at hh ⊢
            exact hh
        · have heb : e ∉ B := fun h => he (hB h)
          simp [he, heb]
    rw [heq]
    refine MeasurableSet.iInter fun e => ?_
    split_ifs
    · exact measurableSet_edgeOccupancy e.val
    · exact (measurableSet_edgeOccupancy e.val).compl
  · have heq : interiorConfigurationEvent E B = ∅ := by
      refine Set.eq_empty_of_forall_not_mem fun ω hω => hB ?_
      intro e he
      change ω.edgeSet ∩ (↑E : Set (Sym2 (Lattice d))) = ↑B at hω
      exact (Set.ext_iff.mp hω e |>.mpr he).2
    rw [heq]
    exact MeasurableSet.empty

private theorem interiorEvents_pairwiseDisjoint {d : ℕ} (E : Finset (Sym2 (Lattice d))) :
    Set.PairwiseDisjoint (↑E.powerset : Set (Finset (Sym2 (Lattice d))))
      (interiorConfigurationEvent E) := by
  intro B _ B' _ hne
  apply Set.disjoint_left.mpr
  intro ω hω hω'
  apply hne
  apply Finset.coe_injective
  exact hω.symm.trans hω'

private theorem interiorEvents_union {d : ℕ} (E : Finset (Sym2 (Lattice d))) :
    (⋃ B ∈ E.powerset, interiorConfigurationEvent E B) = Set.univ := by
  classical
  ext ω
  simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
  refine ⟨E.filter (fun e => e ∈ ω.edgeSet),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  change ω.edgeSet ∩ (↑E : Set (Sym2 (Lattice d))) = _
  ext e
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, and_comm]

/-- Average a full-configuration observable by summing over all possible
interiors with the corresponding Gibbs weights, holding the exterior fixed. -/
theorem IsWiredGibbs.lintegral_reconstructed_eq {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    {E : Finset (Sym2 (Lattice d))} (hE : ∀ e ∈ E, IsLatticeEdge e)
    {f : Configuration d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂μ) = ∫⁻ ω, ∑ B ∈ E.powerset,
      wiredLocalProbability β E B ω * f (replaceInterior E B ω) ∂μ := by
  classical
  have hm (B : Finset (Sym2 (Lattice d))) :
      Measurable[exteriorMeasurableSpace E] (fun ω => f (replaceInterior E B ω)) :=
    hf.comp (measurable_replaceInterior E B)
  have hF (B : Finset (Sym2 (Lattice d))) :
      (∫⁻ ω in interiorConfigurationEvent E B, f ω ∂μ) =
        ∫⁻ ω in interiorConfigurationEvent E B, f (replaceInterior E B ω) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_interiorConfigurationEvent E B)]
      with ω hω
    rw [replaceInterior_eq_on_interior hω]
  conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← interiorEvents_union E]
  rw [lintegral_biUnion_finset (interiorEvents_pairwiseDisjoint E)
      (fun B _ => measurableSet_interiorConfigurationEvent E B) f,
    lintegral_finset_sum _ (fun B hB => ((measurable_wiredLocalProbability β E B).mul (hm B)).mono
      (exteriorMeasurableSpace_le E) le_rfl)]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [hF B]
  exact hG.lintegral_exterior_eq hE (Finset.mem_powerset.mp hB) (hm B)

/-- Real-valued form of DLR integration for a nonnegative measurable observable. -/
theorem IsWiredGibbs.integral_reconstructed_eq {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    {E : Finset (Sym2 (Lattice d))} (hE : ∀ e ∈ E, IsLatticeEdge e)
    {f : Configuration d → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω) :
    (∫ ω, f ω ∂μ) = ∫ ω, ∑ B ∈ E.powerset,
      (wiredLocalProbability β E B ω).toReal * f (replaceInterior E B ω) ∂μ := by
  let g (ω : Configuration d) :=
    ∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal * f (replaceInterior E B ω)
  have hg : Measurable g := by
    apply Finset.measurable_sum
    intro B _
    exact (((measurable_wiredLocalProbability β E B).mono
      (exteriorMeasurableSpace_le E) le_rfl).ennreal_toReal).mul
      (hf.comp ((measurable_replaceInterior E B).mono (exteriorMeasurableSpace_le E) le_rfl))
  have hgn (ω : Configuration d) : 0 ≤ g ω :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hn _))
  have hconv (ω : Configuration d) :
      ENNReal.ofReal (g ω) = ∑ B ∈ E.powerset,
        wiredLocalProbability β E B ω * ENNReal.ofReal (f (replaceInterior E B ω)) := by
    rw [show g ω = _ from rfl,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hn _))]
    apply Finset.sum_congr rfl
    intro B _
    have hfin : wiredLocalProbability β E B ω ≠ ⊤ := by
      unfold wiredLocalProbability
      split <;> simp
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  change ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgn) hg.aestronglyMeasurable]
  simp_rw [hconv]
  exact congrArg ENNReal.toReal (hG.lintegral_reconstructed_eq hE hf.ennreal_ofReal)

end ArborealGas
