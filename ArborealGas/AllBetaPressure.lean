import ArborealGas.LatticePressure

/-!
# A lower bound on the periodic probability of an unmarked root

We use monotonicity at each finite volume to compare the pressure averaged
over (0,s] to the value at a much smaller field h. No positive-field
thermodynamic limit or lower bound on the percolation probability is needed.
-/

namespace ArborealGas

open Filter MeasureTheory Set
open scoped Topology

/-- In the rescaled pressure integral, the exceptional interval (0,a] costs
at most a. On the rest of the interval we have h < s * u. -/
theorem periodicPressure_le_cutoff (p : ℝ → ℝ) (hMeas : Measurable p)
    (hBound : ∀ t, 0 < t → 0 ≤ p t ∧ p t ≤ 1)
    (hAnti : ∀ h t, 0 < h → h < t → p t ≤ p h)
    {s a h : ℝ} (hs : 0 < s) (ha : 0 < a) (hh : 0 < h) (hsmall : h < s * a) :
    periodicPressure p s ≤ a + p h := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have hInt : Integrable (fun u => p (s * u)) ν := by
    apply (integrable_const (1 : ℝ)).mono'
      (hMeas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with u hu
    have hb := hBound _ (mul_pos hs hu.1)
    change ‖p (s * u)‖ ≤ 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  have hInd : Integrable ((Ioc 0 a).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hConst : (∫ _ : ℝ, p h ∂ν) = p h := by
    dsimp only [ν]
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le zero_le_one]
    simp
  have hMass : ν.real (Ioc 0 a) ≤ a := by
    dsimp only [ν]
    rw [measureReal_restrict_apply measurableSet_Ioc]
    calc
      _ ≤ volume.real (Ioc 0 a) := measureReal_mono inter_subset_left (by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)
      _ = a := by rw [Real.volume_real_Ioc_of_le ha.le, sub_zero]
  calc
    periodicPressure p s ≤
        ∫ u, (Ioc 0 a).indicator (1 : ℝ → ℝ) u + p h ∂ν := by
      apply integral_mono_ae hInt (hInd.add (integrable_const _))
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
        with u hu
      change p (s * u) ≤ (Ioc 0 a).indicator (1 : ℝ → ℝ) u + p h
      by_cases hu' : u ∈ Ioc 0 a
      · rw [indicator_of_mem hu', Pi.one_apply]
        exact (hBound _ (mul_pos hs hu.1)).2.trans (le_add_of_nonneg_right (hBound h hh).1)
      · rw [indicator_of_not_mem hu', zero_add]
        have hau : a < u := lt_of_not_ge fun hua => hu' ⟨hu.1, hua⟩
        exact hAnti h _ hh (hsmall.trans (mul_lt_mul_of_pos_left hau hs))
    _ = ν.real (Ioc 0 a) + p h := by
      rw [integral_add hInd (integrable_const _), integral_indicator_one measurableSet_Ioc, hConst]
    _ ≤ a + p h := add_le_add hMass le_rfl

/-- The root pressure approaches the probability that the root tree is finite. -/
theorem rootTreePressure_limit {d : ℕ} (μ : Measure (Configuration d))
    [IsFiniteMeasure μ] (s : ℕ → ℝ)
    (hs : ∀ n, 0 < s n) (hlim : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => rootTreePressure μ (s n)) atTop (𝓝 (δ μ {0})) := by
  refine finiteTreePressure_limit μ (separatedFinite {0}) ?_
    (fun ω => ((tree ω 0).ncard : ℝ)) ?_ ?_ s hs hlim
  · exact measurableSet_separatedFinite _
  · exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_tree_ncard 0)
  · intro ω hω
    have hfin : (tree ω (0 : Lattice d)).Finite := hω.1 0 (Finset.mem_singleton_self 0)
    have hmem : (0 : Lattice d) ∈ tree ω 0 :=
      SimpleGraph.ConnectedComponent.eq.mpr SimpleGraph.Reachable.rfl
    change (0 : ℝ) < ((tree ω 0).ncard : ℝ)
    exact_mod_cast (Set.ncard_pos hfin).mpr ⟨0, hmem⟩

/-- A one-sided estimate with the volume limit taken before the field
limit. In fact the volume threshold works uniformly for 0 < h < η. -/
theorem rootDensity_le_periodic_eventually {d : ℕ} (μ : Measure (Configuration d))
    [IsFiniteMeasure μ] (p : ℕ → ℝ → ℝ) (hMeas : ∀ n, Measurable (p n))
    (hBound : ∀ n s, 0 < s → 0 ≤ p n s ∧ p n s ≤ 1)
    (hAnti : ∀ n h s, 0 < h → h < s → p n s ≤ p n h)
    (err : ℝ → ℕ → ℝ) (hErr : ∀ h > 0, Tendsto (err h) atTop (𝓝 0))
    (hJensen : ∀ h > 0, ∀ n, rootTreePressure μ h ≤ periodicPressure (p n) h + err h n) :
    ∀ ε > 0, ∃ η > 0, ∃ N, ∀ h, 0 < h → h < η →
      ∀ n ≥ N, δ μ {0} - ε ≤ p n h := by
  intro ε hε
  have ha : 0 < ε / 3 := by positivity
  let s (m : ℕ) : ℝ := 1 / (m + 1)
  have hs (m : ℕ) : 0 < s m := by dsimp [s]; positivity
  have hlim := rootTreePressure_limit μ s hs tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self (δ μ {0}) ha))).exists
  have hroot : δ μ {0} - ε / 3 < rootTreePressure μ (s m) := hm
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hErr (s m) (hs m)).eventually (gt_mem_nhds ha))
  refine ⟨s m * (ε / 3), mul_pos (hs m) ha, N, fun h hh hsmall n hn => ?_⟩
  have hupper := periodicPressure_le_cutoff (p n) (hMeas n) (hBound n) (hAnti n)
    (hs m) ha hh hsmall
  have herr : err (s m) n < ε / 3 := hN n hn
  linarith only [hroot, hJensen (s m) (hs m) n, hupper, herr]

end ArborealGas
