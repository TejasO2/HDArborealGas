import ArborealGas.BoundaryProof
import ArborealGas.CountMeasurable
import ArborealGas.DiffuseResampling

/-! A common finite translation window for the diffuse tilt and every test pattern. -/

namespace ArborealGas

open MeasureTheory
open scoped BigOperators

/-- The finite Gibbs average of the translated observable. -/
noncomputable def translatedResamplingMoment {d : ℕ} (β : ℝ)
    (E : Finset (Sym2 (Lattice d))) (f : Configuration d → ℝ)
    (a : Lattice d) (ω : Configuration d) : ℝ :=
  ∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal *
    f (translateConfiguration a (replaceInterior E B ω))

private theorem sum_real_wiredLocalProbability {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    (∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal) = 1 := by
  have he (B : Finset (Sym2 (Lattice d))) : wiredLocalProbability β E B ω ≠ ⊤ := by
    unfold wiredLocalProbability
    split <;> simp
  simpa only [ENNReal.toReal_sum (fun B _ => he B), ENNReal.toReal_one] using
    congrArg ENNReal.toReal (sum_wiredLocalProbability β hβ E ω)

theorem translatedResamplingMoment_bounds {d : ℕ} {β lo hi : ℝ}
    (hβ : 0 ≤ β) (E : Finset (Sym2 (Lattice d))) (f : Configuration d → ℝ)
    (hf : ∀ ω, lo ≤ f ω ∧ f ω ≤ hi) (a : Lattice d) (ω : Configuration d) :
    lo ≤ translatedResamplingMoment β E f a ω ∧
      translatedResamplingMoment β E f a ω ≤ hi := by
  have hlow := Finset.sum_le_sum (s := E.powerset) fun B _ =>
    mul_le_mul_of_nonneg_left (hf (translateConfiguration a (replaceInterior E B ω))).1
      (ENNReal.toReal_nonneg (a := wiredLocalProbability β E B ω))
  have hhigh := Finset.sum_le_sum (s := E.powerset) fun B _ =>
    mul_le_mul_of_nonneg_left (hf (translateConfiguration a (replaceInterior E B ω))).2
      (ENNReal.toReal_nonneg (a := wiredLocalProbability β E B ω))
  rw [← Finset.sum_mul, sum_real_wiredLocalProbability hβ, one_mul] at hlow hhigh
  exact ⟨hlow,hhigh⟩

theorem measurable_translatedResamplingMoment {d : ℕ} (β : ℝ)
    (E : Finset (Sym2 (Lattice d))) {f : Configuration d → ℝ}
    (hf : Measurable f) (a : Lattice d) :
    Measurable (translatedResamplingMoment β E f a) := by
  apply Finset.measurable_sum
  intro B _
  exact (((measurable_wiredLocalProbability β E B).mono
      (exteriorMeasurableSpace_le E) le_rfl).ennreal_toReal).mul
    ((hf.comp (measurable_translateConfiguration a)).comp
      ((measurable_replaceInterior E B).mono (exteriorMeasurableSpace_le E) le_rfl))

theorem IsWiredGibbs.integral_sum_translatedResamplingMoment {d : ℕ} {β M : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    (hstat : TranslationInvariantLaw μ)
    {E : Finset (Sym2 (Lattice d))} (hE : ∀ e ∈ E, IsLatticeEdge e)
    {f : Configuration d → ℝ} (hf : Measurable f)
    (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ M) (J : Finset (Lattice d)) :
    (∫ ω, ∑ a ∈ J, translatedResamplingMoment β E f a ω ∂μ) =
      (J.card : ℝ) * ∫ ω, f ω ∂μ := by
  letI : IsProbabilityMeasure μ := hG.2.1
  have hi (a : Lattice d) : Integrable (translatedResamplingMoment β E f a) μ := by
    apply (integrable_const M).mono'
      (measurable_translatedResamplingMoment β E hf a).aestronglyMeasurable
    filter_upwards with ω
    have h := translatedResamplingMoment_bounds hG.1.le E f hb a ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  rw [integral_finset_sum J (fun a _ => hi a)]
  calc
    _ = ∑ _a ∈ J, ∫ ω, f ω ∂μ := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = ∫ ω, f (translateConfiguration a ω) ∂μ :=
          (hG.integral_reconstructed_eq hE (hf.comp (measurable_translateConfiguration a))
            (fun ω => (hb (translateConfiguration a ω)).1)).symm
        _ = _ := by
          simpa only [hstat a, Function.comp_apply] using
            (integral_map (μ := μ) (measurable_translateConfiguration a).aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by simp

theorem diffusePatternWeight_le_weight {d : ℕ} (m r : ℕ) (S : Finset (Lattice d))
    (ω : Configuration d) : diffusePatternWeight m r S ω ≤ diffuseWeight m r ω := by
  classical
  rw [diffusePatternWeight, Set.indicator_apply]
  split_ifs
  · apply mul_le_of_le_one_right (zero_le_one.trans (diffuseWeight_nonneg m r ω))
    calc
      _ ≤ ∏ _a ∈ S, (1 : ℝ) := by
        apply Finset.prod_le_prod
        · intro i _
          positivity
        · intro i _
          apply inv_le_one_of_one_le₀
          exact le_add_of_nonneg_right (by positivity)
      _ = _ := by simp
  · exact zero_le_one.trans (diffuseWeight_nonneg m r ω)

/-- The stationary diffuse probability is the normalized weighted average
of its conditional probabilities over any nonempty finite translation window. -/
theorem IsWiredGibbs.diffuseLocalProbability_weightedWindow {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    (hstat : TranslationInvariantLaw μ)
    {E : Finset (Sym2 (Lattice d))} (hE : ∀ e ∈ E, IsLatticeEdge e)
    (J : Finset (Lattice d)) (hJ : J.Nonempty) (m r : ℕ) (S : Finset (Lattice d)) :
    let weight := translatedResamplingMoment β E (diffuseWeight m r)
    let numerator := translatedResamplingMoment β E (diffusePatternWeight m r S)
    diffuseLocalProbability μ m r S =
      weightedBoundaryAverage μ J weight (fun a ω => numerator a ω / weight a ω) := by
  dsimp only
  let weight := translatedResamplingMoment β E (diffuseWeight m r)
  let numerator := translatedResamplingMoment β E (diffusePatternWeight m r S)
  have hw (a : Lattice d) (ω : Configuration d) : weight a ω ≠ 0 :=
    (zero_lt_one.trans_le (translatedResamplingMoment_bounds hG.1.le E _
      (fun ν => ⟨diffuseWeight_nonneg m r ν, diffuseWeight_le_exp m r ν⟩) a ω).1).ne'
  have hcancel (a : Lattice d) (ω : Configuration d) :
      weight a ω * (numerator a ω / weight a ω) = numerator a ω := by
    rw [mul_div_assoc', mul_comm (weight a ω), mul_div_cancel_right₀ _ (hw a ω)]
  change (∫ ω, diffusePatternWeight m r S ω ∂μ) / (∫ ω, diffuseWeight m r ω ∂μ) =
    weightedBoundaryAverage μ J weight (fun a ω => numerator a ω / weight a ω)
  unfold weightedBoundaryAverage
  simp_rw [hcancel]
  rw [hG.integral_sum_translatedResamplingMoment hstat hE (measurable_diffusePatternWeight m r S)
      (fun ω => ⟨diffusePatternWeight_nonneg m r S ω,
        (diffusePatternWeight_le_weight m r S ω).trans (diffuseWeight_le_exp m r ω)⟩) J,
    hG.integral_sum_translatedResamplingMoment hstat hE (measurable_diffuseWeight m r)
      (fun ω => ⟨zero_le_one.trans (diffuseWeight_nonneg m r ω), diffuseWeight_le_exp m r ω⟩) J]
  exact (mul_div_mul_left _ _ (by exact_mod_cast hJ.card_pos.ne')).symm

end ArborealGas
