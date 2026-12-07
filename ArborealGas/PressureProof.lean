import ArborealGas.DiffuseField
import ArborealGas.LatticePressure
import ArborealGas.CountMeasurable
import ArborealGas.GibbsIntegration

/-!
# The wired contribution to the finite-volume pressure

The contribution of every actual finite tree can be lower-bounded by
dividing the logarithm of its field weight among the sites in the box.
This estimate is pointwise before averaging. The lower bound on its
expectation uses only translation invariance.
-/

namespace ArborealGas

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

/-- The uniform field factor of the wired classes meeting a finite support. -/
noncomputable def wiredFieldWeight {d : ℕ} (V : Finset (Lattice d))
    (h : ℝ) (ω : Configuration d) : ℝ :=
  ∏ C ∈ V.image (augmentedSection V ω), (1 + h * (C.card : ℝ))

/-- The field's normalized logarithmic gain from an individual class. -/
noncomputable def pressureGain (h size : ℝ) : ℝ :=
  Real.log (1 + h * size) / (h * size)

private theorem pressureGain_nonneg {h size : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ size) :
    0 ≤ pressureGain h size := by
  unfold pressureGain
  exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hh hs))) (mul_nonneg hh hs)

private theorem pressureGain_le_one {h size : ℝ} (hh : 0 < h) (hs : 0 < size) :
    pressureGain h size ≤ 1 := by
  have hmul := mul_pos hh hs
  apply (div_le_iff₀ hmul).mpr
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + h * size by positivity)
  linarith

/-- The contribution per site decreases with the class size. -/
theorem pressureGain_antitone {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    pressureGain h b ≤ pressureGain h a := by
  have hb := ha.trans_le hab
  have hl : 0 ≤ a / b := div_nonneg ha.le hb.le
  have hu : a / b ≤ 1 := (div_le_one hb).mpr hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 + h * b : ℝ) ∈ Ioi 0 by simp only [mem_Ioi]; positivity)
    (show (1 : ℝ) ∈ Ioi 0 by simp)
    hl (sub_nonneg.mpr hu) (show a / b + (1 - a / b) = 1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hlog
  have heq : a / b * (1 + h * b) + (1 - a / b) * 1 = 1 + h * a := by
    field_simp [hb.ne']
    ring
  rw [heq] at hlog
  unfold pressureGain
  have hden := mul_pos hh ha
  apply (le_div_iff₀ hden).mpr
  calc
    Real.log (1 + h * b) / (h * b) * (h * a)
        = a / b * Real.log (1 + h * b) := by
          field_simp [hh.ne', hb.ne']
          ring
    _ ≤ _ := hlog

private theorem augmentedSection_card_pos {d : ℕ} (ω : Configuration d)
    (V : Finset (Lattice d)) {a : Lattice d} (ha : a ∈ V) :
    0 < (augmentedSection V ω a).card := by
  classical
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, mem_own_wiredAugmentedClass ω a⟩⟩

/-- Distribute the class logarithms equally among the sites in each finite
section. The factors of h cancel with the normalized logarithm. -/
theorem sum_pressureGain_augmentedSection {d : ℕ} (ω : Configuration d)
    (V : Finset (Lattice d)) {h : ℝ} (hh : 0 < h) :
    (∑ a ∈ V, pressureGain h ((augmentedSection V ω a).card : ℝ)) =
      Real.log (wiredFieldWeight V h ω) / h := by
  classical
  unfold wiredFieldWeight
  rw [Real.log_prod _ _ (fun C _ => by positivity)]
  rw [Finset.sum_div]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := V) (t := V.image (augmentedSection V ω)) (g := augmentedSection V ω)
    (f := fun a => pressureGain h ((augmentedSection V ω a).card : ℝ))
    (fun a ha => Finset.mem_image_of_mem _ ha)]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
  have hCard : 0 < ((augmentedSection V ω a).card : ℝ) := by
    exact_mod_cast augmentedSection_card_pos ω V ha
  have hfiber : V.filter (fun b => augmentedSection V ω b = augmentedSection V ω a) =
      augmentedSection V ω a := by
    ext b
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hb, heq⟩
      exact Finset.mem_filter.mpr ⟨hb, (mem_wiredAugmentedClass_iff ω b a).mpr
        ((augmentedSection_eq_iff_of_mem ω V hb).mp heq)⟩
    · intro hb
      obtain ⟨hV, hw⟩ := Finset.mem_filter.mp hb
      exact ⟨hV, (augmentedSection_eq_iff_of_mem ω V hV).mpr
        ((mem_wiredAugmentedClass_iff ω b a).mp hw)⟩
  calc
    _ = ∑ _b ∈ V.filter (fun b => augmentedSection V ω b = augmentedSection V ω a),
        pressureGain h ((augmentedSection V ω a).card : ℝ) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [(Finset.mem_filter.mp hb).2]
    _ = _ := by
      rw [hfiber, Finset.sum_const, nsmul_eq_mul]
      unfold pressureGain
      field_simp [hh.ne', hCard.ne']
      ring

/-- The contribution to the finite-tree pressure from a site. -/
noncomputable def finiteSitePressureGain {d : ℕ} (h : ℝ) (a : Lattice d)
    (ω : Configuration d) : ℝ :=
  (percolatesAt a)ᶜ.indicator (fun ω => pressureGain h ((tree ω a).ncard : ℝ)) ω

theorem finiteSitePressureGain_le_augmentedSection {d : ℕ} (ω : Configuration d)
    (V : Finset (Lattice d)) {h : ℝ} (hh : 0 < h) {a : Lattice d} (ha : a ∈ V) :
    finiteSitePressureGain h a ω ≤ pressureGain h ((augmentedSection V ω a).card : ℝ) := by
  classical
  have hsize : 0 < ((augmentedSection V ω a).card : ℝ) := by
    exact_mod_cast augmentedSection_card_pos ω V ha
  by_cases hω : ω ∈ percolatesAt a
  · rw [finiteSitePressureGain, Set.indicator_of_not_mem (by simpa using hω)]
    exact pressureGain_nonneg hh.le hsize.le
  · rw [finiteSitePressureGain, Set.indicator_of_mem hω]
    refine pressureGain_antitone hh hsize ?_
    have ht : (tree ω a).Finite := by simpa [percolatesAt, Set.Infinite] using hω
    have hsub : (↑(augmentedSection V ω a) : Set (Lattice d)) ⊆ tree ω a := by
      intro b hb
      exact by simpa [augmentedSection, wiredAugmentedClass, hω] using
        (Finset.mem_filter.mp hb).2
    have hcard := Set.ncard_le_ncard hsub ht
    rw [Set.ncard_coe_Finset] at hcard
    exact_mod_cast hcard


theorem measurable_finiteSitePressureGain {d : ℕ} (h : ℝ) (a : Lattice d) :
    Measurable (finiteSitePressureGain h a) := by
  have hm : Measurable (fun ω : Configuration d => ((tree ω a).ncard : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_tree_ncard a)
  unfold finiteSitePressureGain pressureGain
  apply Measurable.indicator _ (measurableSet_percolatesAt a).compl
  exact (Real.measurable_log.comp (measurable_const.add (measurable_const.mul hm))).div
    (measurable_const.mul hm)

private theorem pressure_translated_root_ncard {d : ℕ} (ω : Configuration d) (a : Lattice d) :
    (tree (translateConfiguration a ω) 0).ncard = (tree ω a).ncard := by
  let e := Equiv.addRight a
  let φ : translateConfiguration a ω ≃g ω := SimpleGraph.Iso.comap e ω
  have he : tree (translateConfiguration a ω) 0 = e ⁻¹' tree ω a := by
    ext b
    change (translateConfiguration a ω).connectedComponentMk b =
      (translateConfiguration a ω).connectedComponentMk 0 ↔ ω.connectedComponentMk (e b) =
        ω.connectedComponentMk a
    simp only [SimpleGraph.ConnectedComponent.eq]
    have hzero : φ 0 = a := by
      change 0 + a = a
      simp
    have hb : φ b = e b := rfl
    calc
      _ ↔ ω.Reachable (φ b) (φ 0) :=
        (SimpleGraph.Iso.reachable_iff (φ := φ)).symm
      _ ↔ _ := by rw [hb, hzero]
  rw [he, ← Set.ncard_image_of_injOn e.injective.injOn, Set.image_preimage_eq _ e.surjective]

private theorem finiteSitePressureGain_translate {d : ℕ} (h : ℝ) (a : Lattice d)
    (ω : Configuration d) :
    finiteSitePressureGain h 0 (translateConfiguration a ω) = finiteSitePressureGain h a ω := by
  classical
  have he := congrArg (fun s : Set (Configuration d) => ω ∈ s)
    (preimage_translate_percolatesAt a 0)
  have he' : translateConfiguration a ω ∈ percolatesAt 0 ↔ ω ∈ percolatesAt a := by
    convert Iff.of_eq he using 1; simp
  unfold finiteSitePressureGain
  rw [Set.indicator_apply, Set.indicator_apply, pressure_translated_root_ncard]
  simp only [Set.mem_compl_iff, he']

private theorem finiteSitePressureGain_bounded {d : ℕ} {h : ℝ} (hh : 0 < h)
    (a : Lattice d) (ω : Configuration d) :
    0 ≤ finiteSitePressureGain h a ω ∧ finiteSitePressureGain h a ω ≤ 1 := by
  by_cases hω : ω ∈ percolatesAt a
  · rw [finiteSitePressureGain, Set.indicator_of_not_mem (by simpa using hω)]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [finiteSitePressureGain, Set.indicator_of_mem hω]
    have ht : (tree ω a).Finite := by simpa [Set.Infinite, percolatesAt] using hω
    have hn : 0 < ((tree ω a).ncard : ℝ) := by
      have hm : a ∈ tree ω a := by
        exact SimpleGraph.ConnectedComponent.eq.mpr SimpleGraph.Reachable.rfl
      exact_mod_cast (Set.ncard_pos ht).mpr ⟨a, hm⟩
    exact ⟨pressureGain_nonneg hh.le hn.le, pressureGain_le_one hh hn⟩

theorem integral_finiteSitePressureGain {d : ℕ} {μ : Measure (Configuration d)}
    (hstat : TranslationInvariantLaw μ) (h : ℝ) (a : Lattice d) :
    (∫ ω, finiteSitePressureGain h a ω ∂μ) = rootTreePressure μ h := by
  have heq : rootTreePressure μ h = ∫ ω, finiteSitePressureGain h 0 ω ∂μ := by
    unfold rootTreePressure finiteSitePressureGain finiteTreePressure
    rw [separatedFinite_singleton]
    rfl
  calc
    (∫ ω, finiteSitePressureGain h a ω ∂μ) =
        ∫ ω, finiteSitePressureGain h 0 (translateConfiguration a ω) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => (finiteSitePressureGain_translate h a ω).symm)
    _ = ∫ ω, finiteSitePressureGain h 0 ω ∂(μ.map (translateConfiguration a)) :=
      (integral_map (measurable_translateConfiguration a).aemeasurable
        (measurable_finiteSitePressureGain h 0).aestronglyMeasurable).symm
    _ = rootTreePressure μ h := by rw [hstat a, heq]

theorem measurable_augmentedSection_pressureGain {d : ℕ} (V : Finset (Lattice d))
    (h : ℝ) (a : Lattice d) :
    Measurable (fun ω : Configuration d => pressureGain h ((augmentedSection V ω a).card : ℝ)) := by
  classical
  have heq : (fun ω : Configuration d => ((augmentedSection V ω a).card : ℝ)) =
      fun ω => ∑ b ∈ V, if b ∈ wiredAugmentedClass ω a then 1 else 0 := by
    funext ω
    simp only [augmentedSection, Finset.sum_boole]
  have hm : Measurable (fun ω : Configuration d => ((augmentedSection V ω a).card : ℝ)) := by
    rw [heq]
    exact Finset.measurable_sum _ (fun b _ =>
      Measurable.ite (measurable_wiredClass_mem a b) measurable_const measurable_const)
  unfold pressureGain
  exact (Real.measurable_log.comp (measurable_const.add (measurable_const.mul hm))).div
    (measurable_const.mul hm)

/-- Averaging the pointwise bound over a stationary law gives the finite-tree
lower bound on the expected logarithmic field weight. -/
theorem rootTreePressure_le_expected_wiredFieldWeight {d : ℕ}
    {μ : Measure (Configuration d)} [IsFiniteMeasure μ] (hstat : TranslationInvariantLaw μ)
    {V : Finset (Lattice d)} (hV : V.Nonempty) {h : ℝ} (hh : 0 < h) :
    rootTreePressure μ h ≤
      (∫ ω, Real.log (wiredFieldWeight V h ω) / h ∂μ) / (V.card : ℝ) := by
  let f (a : Lattice d) := finiteSitePressureGain h a
  let g (a : Lattice d) (ω : Configuration d) := pressureGain h ((augmentedSection V ω a).card : ℝ)
  have hf (a : Lattice d) : Integrable (f a) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_finiteSitePressureGain h a).aestronglyMeasurable ?_
    filter_upwards with ω
    have hb := finiteSitePressureGain_bounded hh a ω
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hg (a : Lattice d) (ha : a ∈ V) : Integrable (g a) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_augmentedSection_pressureGain V h a).aestronglyMeasurable ?_
    filter_upwards with ω
    have hn : 0 < ((augmentedSection V ω a).card : ℝ) := by
      exact_mod_cast augmentedSection_card_pos ω V ha
    change ‖pressureGain h ((augmentedSection V ω a).card : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pressureGain_nonneg hh.le hn.le)]
    exact pressureGain_le_one hh hn
  have hab : ∀ a ∈ V, (∫ ω, f a ω ∂μ) ≤ ∫ ω, g a ω ∂μ := by
    exact fun a ha => integral_mono (hf a) (hg a ha)
      (fun ω => finiteSitePressureGain_le_augmentedSection ω V hh ha)
  have hc : 0 < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  apply (le_div_iff₀ hc).mpr
  calc
    rootTreePressure μ h * (V.card : ℝ) = ∑ a ∈ V, ∫ ω, f a ω ∂μ := by
      simp [f, integral_finiteSitePressureGain hstat, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ a ∈ V, ∫ ω, g a ω ∂μ := Finset.sum_le_sum hab
    _ = _ := by
      rw [← integral_finset_sum V hg]
      exact integral_congr_ae (Eventually.of_forall fun ω =>
        sum_pressureGain_augmentedSection ω V hh)


private theorem localProbability_ne_top {d : ℕ} (β : ℝ)
    (E B : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    wiredLocalProbability β E B ω ≠ ⊤ := by
  classical
  unfold wiredLocalProbability
  split_ifs <;> simp

/-- Conditional Jensen for a positive bounded observable under the wired Gibbs
specification, written in terms of the explicitly normalized finite kernel. -/
theorem IsWiredGibbs.integral_log_le_log_resampling {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    {E : Finset (Sym2 (Lattice d))} (hE : ∀ e ∈ E, IsLatticeEdge e)
    {f : Configuration d → ℝ} {M : ℝ}
    (hf : Measurable f) (hf' : ∀ ω, 1 ≤ f ω ∧ f ω ≤ M) :
    (∫ ω, Real.log (f ω) ∂μ) ≤ ∫ ω, Real.log
      (∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal *
        f (replaceInterior E B ω)) ∂μ := by
  classical
  letI : IsProbabilityMeasure μ := hG.2.1
  let m (ω : Configuration d) (B : Finset (Sym2 (Lattice d))) :=
    (wiredLocalProbability β E B ω).toReal
  let avg (k : Configuration d → ℝ) (ω : Configuration d) :=
    ∑ B ∈ E.powerset, m ω B * k (replaceInterior E B ω)
  have hm0 (ω B) : 0 ≤ m ω B := ENNReal.toReal_nonneg
  have hm1 (ω) : ∑ B ∈ E.powerset, m ω B = 1 := by
    have hh := congrArg ENNReal.toReal (sum_wiredLocalProbability β hG.1.le E ω)
    simpa only [ENNReal.toReal_sum (fun _ _ => localProbability_ne_top β E _ ω),
      ENNReal.toReal_one] using hh
  have havg_meas {k : Configuration d → ℝ} (hk : Measurable k) : Measurable (avg k) := by
    unfold avg
    refine Finset.measurable_sum _ fun B hB => ?_
    have hm : Measurable (m · B) :=
      ((measurable_wiredLocalProbability β E B).mono (exteriorMeasurableSpace_le E) le_rfl).ennreal_toReal
    exact hm.mul (hk.comp ((measurable_replaceInterior E B).mono (exteriorMeasurableSpace_le E)
      le_rfl))
  have havg_bounds {k : Configuration d → ℝ} {a b : ℝ}
      (hk : ∀ ω, a ≤ k ω ∧ k ω ≤ b) (ω : Configuration d) :
      a ≤ avg k ω ∧ avg k ω ≤ b := by
    have hleft := Finset.sum_le_sum (s := E.powerset)
      (fun B _ => mul_le_mul_of_nonneg_left (hk (replaceInterior E B ω)).1 (hm0 ω B))
    have hright := Finset.sum_le_sum (s := E.powerset)
      (fun B _ => mul_le_mul_of_nonneg_left (hk (replaceInterior E B ω)).2 (hm0 ω B))
    rw [← Finset.sum_mul, hm1, one_mul] at hleft hright
    exact ⟨hleft, hright⟩
  have hlog_bounds (ω) : 0 ≤ Real.log (f ω) ∧ Real.log (f ω) ≤ Real.log M :=
    ⟨Real.log_nonneg (hf' ω).1,
      Real.log_le_log (zero_lt_one.trans_le (hf' ω).1) (hf' ω).2⟩
  have hlog_avg_bounds (ω) : 0 ≤ Real.log (avg f ω) ∧ Real.log (avg f ω) ≤ Real.log M :=
    ⟨Real.log_nonneg (havg_bounds hf' ω).1,
      Real.log_le_log (zero_lt_one.trans_le (havg_bounds hf' ω).1) (havg_bounds hf' ω).2⟩
  have hi {k : Configuration d → ℝ} (hk : Measurable k)
      (hbound : ∀ ω, 0 ≤ k ω ∧ k ω ≤ Real.log M) : Integrable k μ := by
    refine (integrable_const (Real.log M)).mono' hk.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound ω).1]
    exact (hbound ω).2
  have hmf : Measurable (fun ω => Real.log (f ω)) := Real.measurable_log.comp hf
  have h₁ := hi hmf hlog_bounds
  have h₂ := hi (havg_meas hmf) (havg_bounds hlog_bounds)
  have h₃ := hi (Real.measurable_log.comp (havg_meas hf)) hlog_avg_bounds
  have heq : (∫ ω, Real.log (f ω) ∂μ) =
      ∫ ω, avg (fun ω => Real.log (f ω)) ω ∂μ := by
    have h := hG.lintegral_reconstructed_eq hE hmf.ennreal_ofReal
    have hconv (ω : Configuration d) :
        (∑ B ∈ E.powerset, wiredLocalProbability β E B ω *
            ENNReal.ofReal (Real.log (f (replaceInterior E B ω)))) =
          ENNReal.ofReal (avg (fun ω => Real.log (f ω)) ω) := by
      unfold avg
      rw [ENNReal.ofReal_sum_of_nonneg (fun B _ => mul_nonneg (hm0 ω B) (hlog_bounds _).1)]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [ENNReal.ofReal_mul (hm0 ω B), ENNReal.ofReal_toReal (localProbability_ne_top β E B ω)]
    simp_rw [hconv] at h
    rw [← ofReal_integral_eq_lintegral_ofReal h₁ (Eventually.of_forall (fun ω => (hlog_bounds ω).1)),
      ← ofReal_integral_eq_lintegral_ofReal h₂
        (Eventually.of_forall (fun ω => (havg_bounds hlog_bounds ω).1))] at h
    have ha : 0 ≤ ∫ ω, Real.log (f ω) ∂μ := integral_nonneg (fun ω => (hlog_bounds ω).1)
    have hb : 0 ≤ ∫ ω, avg (fun ω => Real.log (f ω)) ω ∂μ :=
      integral_nonneg (fun ω => (havg_bounds hlog_bounds ω).1)
    simpa only [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] using congrArg ENNReal.toReal h
  rw [heq]
  apply integral_mono h₂ h₃
  intro ω
  exact strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun B _ => hm0 ω B)
    (hm1 ω) (fun B _ => zero_lt_one.trans_le (hf' (replaceInterior E B ω)).1)


theorem wiredFieldWeight_one_le {d : ℕ} (V : Finset (Lattice d)) {h : ℝ} (hh : 0 ≤ h)
    (ω : Configuration d) : 1 ≤ wiredFieldWeight V h ω := by
  classical
  unfold wiredFieldWeight
  calc
    1 = ∏ C ∈ V.image (augmentedSection V ω), (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
      (fun C _ => le_add_of_nonneg_right (mul_nonneg hh (Nat.cast_nonneg _)))

theorem wiredFieldWeight_le_exp {d : ℕ} (V : Finset (Lattice d)) {h : ℝ} (hh : 0 ≤ h)
    (ω : Configuration d) : wiredFieldWeight V h ω ≤ Real.exp (h * (V.card : ℝ)) := by
  classical
  unfold wiredFieldWeight
  calc
    _ ≤ ∏ C ∈ V.image (augmentedSection V ω), Real.exp (h * (C.card : ℝ)) :=
      Finset.prod_le_prod (fun _ _ => by positivity)
        (fun C _ => by simpa only [add_comm] using Real.add_one_le_exp (h * (C.card : ℝ)))
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum, sum_augmentedSection_cards]

theorem measurable_wiredFieldWeight {d : ℕ} (V : Finset (Lattice d)) {h : ℝ} (hh : 0 < h) :
    Measurable (wiredFieldWeight V h) := by
  have he : wiredFieldWeight V h = fun (ω : Configuration d) =>
      Real.exp ((∑ a ∈ V, pressureGain h ((augmentedSection V ω a).card : ℝ)) * h) := by
    funext ω
    rw [sum_pressureGain_augmentedSection ω V hh, div_mul_cancel₀ _ hh.ne',
      Real.exp_log (zero_lt_one.trans_le (wiredFieldWeight_one_le V hh.le ω))]
  rw [he]
  exact Real.measurable_exp.comp ((Finset.measurable_sum _ (fun a _ =>
    measurable_augmentedSection_pressureGain V h a)).mul_const _)

private theorem integral_log_wiredFieldWeight_nonneg {d : ℕ} {μ : Measure (Configuration d)}
    (V : Finset (Lattice d)) {h : ℝ} (hh : 0 < h) :
    0 ≤ ∫ ω, Real.log (wiredFieldWeight V h ω) ∂μ :=
  integral_nonneg (fun ω => Real.log_nonneg (wiredFieldWeight_one_le V hh.le ω))

/-- The sitewise finite-tree pressure is controlled by the expected logarithm
of the conditional finite-volume field moment. -/
theorem IsWiredGibbs.rootTreePressure_le_resamplingMoment {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ) (hstat : TranslationInvariantLaw μ)
    {E : Finset (Sym2 (Lattice d))} (hE : ∀ e ∈ E, IsLatticeEdge e)
    {V : Finset (Lattice d)} (hV : V.Nonempty) {h : ℝ} (hh : 0 < h) :
    rootTreePressure μ h ≤
      (∫ ω, Real.log (∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal *
        wiredFieldWeight V h (replaceInterior E B ω)) ∂μ) / ((V.card : ℝ) * h) := by
  letI : IsProbabilityMeasure μ := hG.2.1
  have hc : 0 < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have hJ := hG.integral_log_le_log_resampling hE
    (measurable_wiredFieldWeight V hh)
    (fun ω => ⟨wiredFieldWeight_one_le V hh.le ω, wiredFieldWeight_le_exp V hh.le ω⟩)
  calc
    _ ≤ (∫ ω, Real.log (wiredFieldWeight V h ω) / h ∂μ) / (V.card : ℝ) :=
      rootTreePressure_le_expected_wiredFieldWeight hstat hV hh
    _ = (∫ ω, Real.log (wiredFieldWeight V h ω) ∂μ) / ((V.card : ℝ) * h) := by
      rw [integral_div, div_div, mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_right hJ (mul_nonneg hc.le hh.le)

end ArborealGas
