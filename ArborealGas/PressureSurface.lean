import ArborealGas.BoundaryGeometry
import ArborealGas.PressureProof

/-!
# Passing from finite field moments to surface-normalized pressure

A multiplicative finite-volume error becomes an additive error after
taking the logarithm, and the boundary-to-volume ratio makes this error
vanish at fixed positive field.
-/

namespace ArborealGas

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

/-- The normalized cost of a fixed number of possible edge insertions per
boundary site. -/
noncomputable def pressureSurfaceError (scale : TorusScale) (d : ℕ) (β h : ℝ)
    (perSite : ℕ) (n : ℕ) : ℝ :=
  ((perSite : ℝ) * Real.log (1 + β) / h) *
    (((boxBoundary d (scale.side n)).card : ℝ) / (boxSites d (scale.side n)).card)

theorem pressureSurfaceError_tendsto_zero (scale : TorusScale) (d : ℕ)
    (β h : ℝ) (perSite : ℕ) :
    Tendsto (pressureSurfaceError scale d β h perSite) atTop (𝓝 0) := by
  unfold pressureSurfaceError
  simpa only [mul_zero] using
    (boxBoundary_fraction_tendsto_zero d scale.side (torusScale_side_tendsto_atTop scale)).const_mul
      ((perSite : ℝ) * Real.log (1 + β) / h)

private theorem wiredFieldMoment_one_le {d : ℕ} {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (V : Finset (Lattice d)) (E : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    1 ≤ ∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal *
      wiredFieldWeight V h (replaceInterior E B ω) := by
  have htop (B : Finset (Sym2 (Lattice d))) : wiredLocalProbability β E B ω ≠ ⊤ := by
    classical
    unfold wiredLocalProbability
    split_ifs <;> simp
  calc
    1 = ∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal * 1 := by
      have he := congrArg ENNReal.toReal (sum_wiredLocalProbability β hβ E ω)
      simpa only [ENNReal.toReal_sum (fun B _ => htop B), ENNReal.toReal_one, mul_one] using he.symm
    _ ≤ _ := Finset.sum_le_sum (fun B _ =>
      mul_le_mul_of_nonneg_left (wiredFieldWeight_one_le V hh _) ENNReal.toReal_nonneg)

theorem card_boxSites_torus (scale : TorusScale) (d n : ℕ) :
    (boxSites d (scale.side n)).card = Fintype.card (TorusSite scale d n) := by
  simp [card_boxSites, TorusSite, Fintype.card_pi, ZMod.card]

/-- An almost-sure pointwise comparison of the finite-volume moment
implies the pressure inequality, with the surface insertion cost. -/
theorem IsWiredGibbs.rootTreePressure_le_torusLog_of_moment_bound {d n perSite : ℕ}
    {β h : ℝ} {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    (hstat : TranslationInvariantLaw μ) (scale : TorusScale) (hh : 0 < h)
    {E : Finset (Sym2 (Lattice d))} (hE : ∀ e ∈ E, IsLatticeEdge e)
    (hMom : ∀ᵐ ω ∂μ, (∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal *
      wiredFieldWeight (boxSites d (scale.side n)) h (replaceInterior E B ω)) ≤
      (1 + β) ^ (perSite * (boxBoundary d (scale.side n)).card) *
        (torusPartition scale d n β h / torusPartition scale d n β 0)) :
    rootTreePressure μ h ≤
      (Real.log (torusPartition scale d n β h) - Real.log (torusPartition scale d n β 0)) /
        ((Fintype.card (TorusSite scale d n) : ℝ) * h) +
      pressureSurfaceError scale d β h perSite n := by
  classical
  letI : IsProbabilityMeasure μ := hG.2.1
  let V := boxSites d (scale.side n)
  let M (ω : Configuration d) := ∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal *
    wiredFieldWeight V h (replaceInterior E B ω)
  let Q := (1 + β) ^ (perSite * (boxBoundary d (scale.side n)).card) *
    (torusPartition scale d n β h / torusPartition scale d n β 0)
  have hV : V.Nonempty := Finset.card_pos.mp (by
    change 0 < (boxSites d (scale.side n)).card
    rw [card_boxSites_torus]
    exact Fintype.card_pos)
  have hVC : 0 < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have hL : 0 ≤ᵐ[μ] fun ω => Real.log (M ω) := by
    filter_upwards with ω
    exact Real.log_nonneg (wiredFieldMoment_one_le hG.1.le hh.le V E ω)
  have hU : (fun ω => Real.log (M ω)) ≤ᵐ[μ] fun _ => Real.log Q := by
    filter_upwards [hMom] with ω hω
    exact Real.log_le_log
      (zero_lt_one.trans_le (wiredFieldMoment_one_le hG.1.le hh.le V E ω)) hω
  have hi := integral_mono_of_nonneg hL (integrable_const (Real.log Q)) hU
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hi
  calc
    _ ≤ (∫ ω, Real.log (M ω) ∂μ) / ((V.card : ℝ) * h) :=
      hG.rootTreePressure_le_resamplingMoment hstat hE hV hh
    _ ≤ Real.log Q / ((V.card : ℝ) * h) :=
      div_le_div_of_nonneg_right hi (mul_nonneg hVC.le hh.le)
    _ = _ := by
      have hβ : 0 < 1 + β := by linarith only [hG.1]
      have hZ (t : ℝ) := torusPartition_pos scale d n β t
      unfold Q pressureSurfaceError
      rw [Real.log_mul (pow_ne_zero _ hβ.ne') (div_ne_zero (hZ h).ne' (hZ 0).ne'),
        Real.log_pow, Real.log_div (hZ h).ne' (hZ 0).ne', Nat.cast_mul,
        ← card_boxSites_torus]
      change _ / ((V.card : ℝ) * h) = _ / ((V.card : ℝ) * h) +
        ((perSite : ℝ) * Real.log (1 + β) / h) *
          (((boxBoundary d (scale.side n)).card : ℝ) / (V.card : ℝ))
      rw [add_div]
      ring

end ArborealGas
