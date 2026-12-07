import ArborealGas.CompactFieldResampling
import ArborealGas.BoundaryComparison

/-! Transfer the pointwise field squeeze through the actual diffuse averaging. -/

namespace ArborealGas

open MeasureTheory Filter
open scoped BigOperators

/-- The diffuse site field is uniformly below any fixed positive field
once its radius is sufficiently large. -/
theorem compactSiteField_eventually_lt {d : ℕ} (hd : 0 < d) (m : ℕ) {h : ℝ} (hh : 0 < h) :
    ∃ R, ∀ r ≥ R, ∀ a x : Lattice d, compactSiteField a m r x < h := by
  obtain ⟨R, hR⟩ := exists_nat_gt ((m : ℝ) / h)
  refine ⟨R, fun r hr a x => ?_⟩
  have hpow : r ≤ (2 * r + 1) ^ d := by
    have hp : 2 * r + 1 ≤ (2 * r + 1) ^ d := by
      calc
        _ = (2 * r + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by omega) (by omega)
    exact (by omega : r ≤ 2 * r + 1).trans hp
  have hcard : (0 : ℝ) < (diffuseCube d r).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0,zero_mem_diffuseCube d r⟩
  have hR' : (R : ℝ) ≤ (diffuseCube d r).card := by
    rw [card_diffuseCube]
    exact_mod_cast hr.trans hpow
  have hs : (m : ℝ) / (diffuseCube d r).card < h := by
    apply (div_lt_iff₀ hcard).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hh).mp (hR.trans_le hR')
  unfold compactSiteField
  split_ifs <;> assumption

/-- Averaging the finite comparisons over a common translation window
gives the required squeeze for the actual diffuse probabilities. -/
theorem IsWiredGibbs.weighted_compact_comparison_of_pointwise
    {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    (hstat : TranslationInvariantLaw μ) {E : Finset (Sym2 (Lattice d))}
    (hE : ∀ e ∈ E, IsLatticeEdge e) (V S J : Finset (Lattice d)) (hJ : J.Nonempty)
    (m r : ℕ) (C : ℝ) (q : Finset (Lattice d) → Lattice d → Configuration d → ℝ)
    (hV : ∀ a ∈ J, (diffuseCube d r).image (fun i => a + i) ⊆ V)
    (hS : ∀ a ∈ J, S.image (fun i => a + i) ⊆ V)
    (hqMeas : ∀ U a, a ∈ J → Measurable (q U a))
    (hqBounds : ∀ᵐ ω ∂μ, ∀ U a, a ∈ J → 0 ≤ q U a ω ∧ q U a ω ≤ 1)
    (hqPoint : ∀ᵐ ω ∂μ, ∀ a ∈ J,
      let p := fun U : Finset (Lattice d) =>
        wiredFieldPattern β V (U.image (fun i => a + i)) E (compactSiteField a m r) ω
      q S a ω ≤ p S ∧ p S ≤ q S a ω + C * ∑ i ∈ S, (p {i} - q {i} a ω)) :
    let w := translatedResamplingMoment β E (diffuseWeight m r)
    weightedBoundaryAverage μ J w (q S) ≤ diffuseLocalProbability μ m r S ∧
      diffuseLocalProbability μ m r S ≤ weightedBoundaryAverage μ J w (q S) +
        C * ∑ i ∈ S, (diffuseLocalProbability μ m r {i} - weightedBoundaryAverage μ J w (q {i})) := by
  classical
  letI : IsProbabilityMeasure μ := hG.2.1
  let w := translatedResamplingMoment β E (diffuseWeight m r)
  let N := fun U : Finset (Lattice d) => translatedResamplingMoment β E (diffusePatternWeight m r U)
  let c := fun (U : Finset (Lattice d)) a ω => N U a ω / w a ω
  have hw a ω : 1 ≤ w a ω ∧ w a ω ≤ Real.exp (m : ℝ) :=
    translatedResamplingMoment_bounds hG.1.le E _
      (fun ω => ⟨diffuseWeight_nonneg m r ω, diffuseWeight_le_exp m r ω⟩) a ω
  have hwM (a : Lattice d) : Measurable (w a) :=
    measurable_translatedResamplingMoment β E (measurable_diffuseWeight m r) a
  have hcM U a : Measurable (c U a) :=
    (measurable_translatedResamplingMoment β E (measurable_diffusePatternWeight m r U) a).div (hwM a)
  have hcb U a ω : 0 ≤ c U a ω ∧ c U a ω ≤ 1 := by
    have hN : 0 ≤ N U a ω :=
      (translatedResamplingMoment_bounds hG.1.le E _
        (fun ω => ⟨diffusePatternWeight_nonneg m r U ω,
          (diffusePatternWeight_le_weight m r U ω).trans (diffuseWeight_le_exp m r ω)⟩) a ω).1
    have hWpos := zero_lt_one.trans_le (hw a ω).1
    refine ⟨div_nonneg hN hWpos.le, (div_le_one hWpos).mpr ?_⟩
    apply Finset.sum_le_sum
    intro B _
    exact mul_le_mul_of_nonneg_left
      (diffusePatternWeight_le_weight m r U _) ENNReal.toReal_nonneg
  have hint {f : Configuration d → ℝ} {a : Lattice d} (hf : Measurable f)
      (hb : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ 1) : Integrable (fun ω => w a ω * f ω) μ := by
    apply (integrable_const (Real.exp (m : ℝ))).mono' ((hwM a).mul hf).aestronglyMeasurable
    filter_upwards [hb] with ω h
    have hnon := zero_le_one.trans (hw a ω).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnon h.1)]
    exact (mul_le_of_le_one_right hnon h.2).trans (hw a ω).2
  have hwPos : 0 < ∫ ω, ∑ a ∈ J, w a ω ∂μ := by
    rw [hG.integral_sum_translatedResamplingMoment hstat hE (measurable_diffuseWeight m r)
      (fun ω => ⟨zero_le_one.trans (diffuseWeight_nonneg m r ω), diffuseWeight_le_exp m r ω⟩) J]
    exact mul_pos (by exact_mod_cast hJ.card_pos)
      (zero_lt_one.trans_le (diffuseNormalization_one_le μ m r))
  have hcomp : ∀ᵐ ω ∂μ, ∀ a ∈ J,
      q S a ω ≤ c S a ω ∧ c S a ω ≤ q S a ω + C * ∑ i ∈ S, (c {i} a ω - q {i} a ω) := by
    filter_upwards [hqPoint] with ω hp a ha
    have heq (U : Finset (Lattice d)) (hU : U ⊆ S) :
        wiredFieldPattern β V (U.image (fun i => a + i)) E (compactSiteField a m r) ω = c U a ω :=
      wiredFieldPattern_compact_eq_resampled hG.1.le E a m r V U (hV a ha)
        ((Finset.image_subset_image hU).trans (hS a ha)) ω
    have hS' := hp a ha
    dsimp only at hS'
    rw [heq S (fun _ h => h)] at hS'
    refine ⟨hS'.1, hS'.2.trans_eq ?_⟩
    congr 2
    exact Finset.sum_congr rfl fun i hi => by rw [heq {i} (Finset.singleton_subset_iff.mpr hi)]
  have hs := weightedBoundaryAverage_squeeze μ J w c q S C hwPos
    (fun U a _ => hint (hcM U a) (Filter.Eventually.of_forall (hcb U a)))
    (fun U a ha => hint (hqMeas U a ha) (hqBounds.mono (fun ω hb => hb U a ha)))
    (Filter.Eventually.of_forall fun ω a _ => zero_le_one.trans (hw a ω).1) hcomp
  have hc (U : Finset (Lattice d)) :
      diffuseLocalProbability μ m r U = weightedBoundaryAverage μ J w (c U) :=
    hG.diffuseLocalProbability_weightedWindow hstat hE J hJ m r U
  simp_rw [← hc] at hs
  exact hs

/-- The common-window field comparison in the concrete wired box. -/
theorem IsWiredGibbs.diffuseBoundaryComparison_of_box {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    (hstat : TranslationInvariantLaw μ) (scale : TorusScale)
    {h : ℝ} (hh : 0 < h) (m r n : ℕ) (S : Finset (Lattice d)) (C : ℝ)
    (hsize : 2 * (diffuseWindowRadius r S + 1) + 1 ≤ scale.side n)
    (hP : ∀ᵐ ω ∂μ, ∀ a ∈ trimmedBox d (scale.side n) (diffuseWindowRadius r S),
      let V := boxSites d (scale.side n)
      let E := boxEdges d (scale.side n)
      let p := fun U => wiredFieldPattern β V (translatedPattern a U) E (compactSiteField a m r) ω
      let q := fun U => wiredFieldPattern β V (translatedPattern a U) E (fun _ => h) ω
      q S ≤ p S ∧ p S ≤ q S + C * ∑ i ∈ S, (p {i} - q {i})) :
    diffuseBoundaryAverage scale β μ h m r n S S ≤ diffuseLocalProbability μ m r S ∧
      diffuseLocalProbability μ m r S ≤ diffuseBoundaryAverage scale β μ h m r n S S +
        C * ∑ i ∈ S, (diffuseLocalProbability μ m r {i} -
          diffuseBoundaryAverage scale β μ h m r n S {i}) := by
  classical
  let side := scale.side n
  let E := boxEdges d side
  let V := boxSites d side
  let J := trimmedBox d side (diffuseWindowRadius r S)
  let Q (U : Finset (Lattice d)) (a : Lattice d) (ω : Configuration d) :=
    if U ⊆ S then wiredFieldPattern β V (translatedPattern a U) E (fun _ => h) ω else 0
  have hJ : J.Nonempty := by
    rw [← Finset.card_pos, card_trimmedBox]
    exact pow_pos (by omega) _
  have hE : ∀ e ∈ E, IsLatticeEdge e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact ⟨x,y,rfl,(mem_boxEdges.mp he).2.2⟩
  have hv (a : Lattice d) (ha : a ∈ J) : (diffuseCube d r).image (fun i => a + i) ⊆ V :=
    (translatedFieldSupport_subset_diffuse_window ha).trans (boxInterior_subset_boxSites d side)
  have hs (U : Finset (Lattice d)) (hU : U ⊆ S) (a : Lattice d) (ha : a ∈ J) :
      (U.image (fun i => a + i)) ⊆ V :=
    (translatedPattern_subset_diffuse_window hU ha).trans (boxInterior_subset_boxSites d side)
  have hQM (U : Finset (Lattice d)) (a : Lattice d) (ha : a ∈ J) : Measurable (Q U a) := by
    by_cases hU : U ⊆ S
    · have heq : Q U a = wiredFieldPattern β V (translatedPattern a U) E (fun _ => h) := by
        funext ω
        exact if_pos hU
      rw [heq]
      exact measurable_wiredFieldPattern_constant β hh E _ (hs U hU a ha)
    · simp [Q,hU]
  have hQB : ∀ᵐ ω ∂μ, ∀ U a, a ∈ J → 0 ≤ Q U a ω ∧ Q U a ω ≤ 1 := by
    filter_upwards with ω
    intro U a _
    by_cases hU : U ⊆ S
    · simpa only [Q, if_pos hU] using
        wiredFieldPattern_range hG.1.le V (translatedPattern a U) E _ (fun _ => hh.le) ω
    · simp [Q,hU]
  have hComp := hG.weighted_compact_comparison_of_pointwise hstat hE V S J hJ m r C Q
    hv (hs S (fun _ h => h)) hQM hQB ?_
  · dsimp only at hComp
    have heq (U : Finset (Lattice d)) (hU : U ⊆ S) :
        weightedBoundaryAverage μ J (translatedResamplingMoment β E (diffuseWeight m r)) (Q U) =
          diffuseBoundaryAverage scale β μ h m r n S U := by
      have hfun : Q U = fun a => wiredFieldPattern β V (translatedPattern a U) E (fun _ => h) := by
        funext a ω
        simp [Q,hU]
      rw [hfun]
      rfl
    rw [heq S (fun _ h => h)] at hComp
    refine ⟨hComp.1, hComp.2.trans_eq ?_⟩
    congr 2
    exact Finset.sum_congr rfl (fun i hi => by rw [heq {i} (Finset.singleton_subset_iff.mpr hi)])
  · filter_upwards [hP] with ω hp
    intro a ha
    have heq (U : Finset (Lattice d)) (hU : U ⊆ S) : Q U a ω =
        wiredFieldPattern β V (translatedPattern a U) E (fun _ => h) ω := if_pos hU
    rw [heq S (fun _ h => h)]
    refine ⟨(hp a ha).1, (hp a ha).2.trans_eq ?_⟩
    congr 2
    exact Finset.sum_congr rfl (fun i hi => by
      rw [heq {i} (Finset.singleton_subset_iff.mpr hi)]
      rfl)

/-- The coefficient in the compact-field singleton error estimate. -/
noncomputable def diffuseComparisonConstant {d : ℕ} (S : Finset (Lattice d)) : ℝ :=
  (2 * (S.card : ℝ)) ^ (S.card - 1)

private theorem sum_translated_singletons {d : ℕ} (a : Lattice d) (S : Finset (Lattice d))
    (f : Finset (Lattice d) → ℝ) :
    (∑ i ∈ translatedPattern a S, f {i}) = ∑ i ∈ S, f (translatedPattern a {i}) := by
  classical
  unfold translatedPattern
  rw [Finset.sum_image (f := fun i => f {i}) (fun _ _ _ _ h => add_left_cancel h)]
  simp only [Finset.image_singleton]

set_option maxHeartbeats 600000 in
theorem IsWiredGibbs.diffuseBoundaryComparison_eventual_of_pointwise {d : ℕ} {β : ℝ} (hd : 0 < d)
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    (hstat : TranslationInvariantLaw μ) (scale : TorusScale)
    (hPoint : ∀ side (ω : Configuration d), IsLatticeForest ω →
      ∀ (t : Lattice d → ℝ) (h : ℝ), (∀ x, 0 ≤ t x) → (∀ x, t x < h) →
      ∀ T : Finset (Lattice d), T ⊆ boxInterior d side →
      let V := boxSites d side
      let E := boxEdges d side
      let p := fun U => wiredFieldPattern β V U E t ω
      let q := fun U => wiredFieldPattern β V U E (fun _ => h) ω
      q T ≤ p T ∧ p T ≤ q T + diffuseComparisonConstant T * ∑ i ∈ T, (p {i} - q {i})) :
    ∀ h, 0 < h → ∀ m, ∃ R, ∀ r ≥ R, ∀ S, ∃ N, ∀ n ≥ N,
      diffuseBoundaryAverage scale β μ h m r n S S ≤ diffuseLocalProbability μ m r S ∧
      diffuseLocalProbability μ m r S ≤ diffuseBoundaryAverage scale β μ h m r n S S +
        diffuseComparisonConstant S * ∑ i ∈ S, (diffuseLocalProbability μ m r {i} -
          diffuseBoundaryAverage scale β μ h m r n S {i}) := by
  intro h hh m
  obtain ⟨R,hR⟩ := compactSiteField_eventually_lt hd m hh
  refine ⟨R, fun r hr S => ?_⟩
  have hN := (torusScale_side_tendsto_atTop scale).eventually_ge_atTop
    (2 * (diffuseWindowRadius r S + 1) + 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hN
  refine ⟨N, fun n hn => hG.diffuseBoundaryComparison_of_box hstat scale hh m r n S _
    (hN n hn) ?_⟩
  filter_upwards [hG.2.2.1] with ω hω
  intro a ha
  have hT : translatedPattern a S ⊆ boxInterior d (scale.side n) :=
    translatedPattern_subset_diffuse_window (fun _ h => h) ha
  have hb := hPoint (scale.side n) ω hω (compactSiteField a m r) h
    (compactSiteField_nonneg a m r) (hR r hr a) (translatedPattern a S) hT
  dsimp only at hb
  let p := fun U => wiredFieldPattern β (boxSites d (scale.side n)) U
    (boxEdges d (scale.side n)) (compactSiteField a m r) ω
  let q := fun U => wiredFieldPattern β (boxSites d (scale.side n)) U
    (boxEdges d (scale.side n)) (fun _ => h) ω
  have hk : diffuseComparisonConstant (translatedPattern a S) = diffuseComparisonConstant S := by
    have hcard : (translatedPattern a S).card = S.card :=
      Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
    simp only [diffuseComparisonConstant,hcard]
  have h2 : p (translatedPattern a S) ≤ q (translatedPattern a S) +
      diffuseComparisonConstant (translatedPattern a S) *
        ∑ i ∈ translatedPattern a S, (p {i} - q {i}) := hb.2
  rw [hk, sum_translated_singletons a S (fun U => p U - q U)] at h2
  exact ⟨hb.1,h2⟩

end ArborealGas
