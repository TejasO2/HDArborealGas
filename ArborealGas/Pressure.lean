import Mathlib

/-!
# Pressure and the density of finite trees

The finite-volume Jensen and boundary estimate bounds the finite-tree
contribution by the pressure increment. Dominated convergence in the
volume and in the field then bounds the probability of a finite root tree.
-/

namespace ArborealGas

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def logGain (h size : ℝ) : ℝ :=
  Real.log (1 + h * size) / (h * size)

private theorem logGain_bounds {h size : ℝ} (hh : 0 < h) (hs : 0 < size) :
    1 / (1 + h * size) ≤ logGain h size ∧ logGain h size ≤ 1 := by
  have hprod := mul_pos hh hs
  have hsum : 0 < 1 + h * size := by linarith
  unfold logGain
  constructor
  · apply (le_div_iff₀ hprod).mpr
    have heq : 1 / (1 + h * size) * (h * size) = 1 - (1 + h * size)⁻¹ := by
      field_simp [hsum.ne']
    rw [heq]
    exact Real.one_sub_inv_le_log_of_pos hsum
  · refine (div_le_iff₀ hprod).mpr ?_
    have hlog := Real.log_le_sub_one_of_pos hsum
    linarith

/-- The finite-tree contribution to the normalized log increment. -/
noncomputable def finiteTreePressure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (finite : Set Ω) (size : Ω → ℝ) (h : ℝ) : ℝ :=
  ∫ ω, finite.indicator (fun ω => logGain h (size ω)) ω ∂μ

theorem finiteTreePressure_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (finite : Set Ω) (hfinite : MeasurableSet finite)
    (size : Ω → ℝ) (hsize : Measurable size) (hpositive : ∀ ω ∈ finite, 0 < size ω)
    (h : ℕ → ℝ) (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => finiteTreePressure μ finite size (h n)) atTop (𝓝 (μ.real finite)) := by
  rw [← integral_indicator_one hfinite]
  unfold finiteTreePressure
  apply tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
  · intro n
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ hfinite
    unfold logGain
    exact (Real.measurable_log.comp (measurable_const.add (measurable_const.mul hsize))).div
      (measurable_const.mul hsize)
  · exact integrable_const _
  · intro n
    filter_upwards with ω
    by_cases hw : ω ∈ finite
    · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]
      have hb := logGain_bounds (hpos n) (hpositive ω hw)
      have hmul := mul_pos (hpos n) (hpositive ω hw)
      rw [abs_of_nonneg ((by positivity : 0 ≤ 1 / (1 + h n * size ω)).trans hb.1)]
      exact hb.2
    · rw [Set.indicator_of_not_mem hw, norm_zero]
      norm_num
  · filter_upwards with ω
    by_cases hw : ω ∈ finite
    · simp only [Set.indicator_of_mem hw]
      have hmul : Tendsto (fun n => h n * size ω) atTop (𝓝 0) := by
        simpa using hlim.mul_const (size ω)
      have hsum : Tendsto (fun n => 1 + h n * size ω) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hmul
      have hlo : Tendsto (fun n => 1 / (1 + h n * size ω)) atTop (𝓝 1) := by
        simpa only [one_div, inv_one] using hsum.inv₀ one_ne_zero
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun n => (logGain_bounds (hpos n) (hpositive ω hw)).1)
        (fun n => (logGain_bounds (hpos n) (hpositive ω hw)).2)
    · simp only [Set.indicator_of_not_mem hw]
      exact tendsto_const_nhds

/-- The torus log increment after rescaling the interval (0,h] to (0,1]. -/
noncomputable def periodicPressure (p : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ u, p (h * u) ∂(volume.restrict (Ioc (0 : ℝ) 1))

private theorem periodicPressure_volumeLimit (p : ℕ → ℝ → ℝ) (qField : ℝ → ℝ)
    (h : ℝ) (hh : 0 < h) (hMeas : ∀ n, Measurable (p n))
    (hBound : ∀ n s, 0 < s → 0 ≤ p n s ∧ p n s ≤ 1)
    (hVolume : ∀ s > 0, Tendsto (fun n => p n s) atTop (𝓝 (qField s))) :
    Tendsto (fun n => periodicPressure (p n) h) atTop (𝓝 (periodicPressure qField h)) := by
  unfold periodicPressure
  apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
  · intro n
    exact ((hMeas n).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with u hu
    have hb := hBound n _ (mul_pos hh hu.1)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with u hu
    exact hVolume _ (mul_pos hh hu.1)

private theorem periodicPressure_fieldLimit (qField : ℝ → ℝ) (q : ℝ)
    (hMeas : Measurable qField) (hBound : ∀ s > 0, 0 ≤ qField s ∧ qField s ≤ 1)
    (hField : Tendsto qField (𝓝[Set.Ioi 0] 0) (𝓝 q))
    (h : ℕ → ℝ) (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => periodicPressure qField (h n)) atTop (𝓝 q) := by
  have hconst : (∫ _ : ℝ, q ∂(volume.restrict (Ioc (0 : ℝ) 1))) = q := by
    rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc]
    simp
  rw [← hconst]
  unfold periodicPressure
  apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
  · intro n
    exact (hMeas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with u hu
    have hb := hBound _ (mul_pos (hpos n) hu.1)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with u hu
    apply hField.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => mul_pos (hpos n) hu.1⟩
    simpa using hlim.mul_const u

/-- Compare the periodic pressure with the contribution from finite trees.
The finite-volume Jensen inequality incorporates the surface error and the
expression for the pressure increment by its singleton derivative. -/
theorem finiteRootProbability_le_periodic {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (finite : Set Ω) (hfinite : MeasurableSet finite)
    (size : Ω → ℝ) (hsize : Measurable size) (hpositive : ∀ ω ∈ finite, 0 < size ω)
    (p : ℕ → ℝ → ℝ) (qField : ℝ → ℝ) (q : ℝ)
    (hMeas : ∀ n, Measurable (p n)) (hFieldMeas : Measurable qField)
    (hBound : ∀ n s, 0 < s → 0 ≤ p n s ∧ p n s ≤ 1)
    (hVolume : ∀ s > 0, Tendsto (fun n => p n s) atTop (𝓝 (qField s)))
    (hField : Tendsto qField (𝓝[Set.Ioi 0] 0) (𝓝 q))
    (err : ℝ → ℕ → ℝ) (hErr : ∀ h > 0, Tendsto (err h) atTop (𝓝 0))
    (hJensen : ∀ h > 0, ∀ n, finiteTreePressure μ finite size h ≤
      periodicPressure (p n) h + err h n) :
    μ.real finite ≤ q := by
  have hComp (h : ℝ) (hh : 0 < h) :
      finiteTreePressure μ finite size h ≤ periodicPressure qField h := by
    have huv := periodicPressure_volumeLimit p qField h hh hMeas hBound hVolume
    have hv : Tendsto (fun n => periodicPressure (p n) h + err h n)
        atTop (𝓝 (periodicPressure qField h)) := by
      simpa using huv.add (hErr h hh)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hv (Eventually.of_forall (hJensen h hh))
  have hFieldBound (s : ℝ) (hs : 0 < s) : 0 ≤ qField s ∧ qField s ≤ 1 :=
    ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hVolume s hs)
        (Eventually.of_forall fun n => (hBound n s hs).1),
      le_of_tendsto_of_tendsto (hVolume s hs) tendsto_const_nhds
        (Eventually.of_forall fun n => (hBound n s hs).2)⟩
  let h (n : ℕ) : ℝ := 1 / (n + 1)
  have hpos (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply le_of_tendsto_of_tendsto
    (finiteTreePressure_limit μ finite hfinite size hsize hpositive h hpos hlim)
    (periodicPressure_fieldLimit qField q hFieldMeas hFieldBound hField h hpos hlim)
  exact Eventually.of_forall fun n => hComp (h n) (hpos n)

end ArborealGas
