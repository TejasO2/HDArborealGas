import ArborealGas.BoundaryGeometry
import ArborealGas.Density

/-!
# Weighted boundary error

The boundary approximation is first obtained conditional on an exterior
configuration. This module proves that multiplying by a bounded compact
partition-function ratio and averaging in the common translation window
preserves the vanishing error. No independence between the random boundary
and that ratio is needed.
-/

namespace ArborealGas

open Filter MeasureTheory
open scoped BigOperators Topology

variable {Ω V : Type*} [MeasurableSpace Ω]

/-- The average over translations and exterior configurations, weighted
by the compact-field partition ratio and divided by its total mass. -/
noncomputable def weightedBoundaryAverage (μ : Measure Ω) (J : Finset V)
    (weight q : V → Ω → ℝ) : ℝ :=
  (∫ ω, ∑ a ∈ J, weight a ω * q a ω ∂μ) /
    (∫ ω, ∑ a ∈ J, weight a ω ∂μ)

/-- A uniform spatial bound for an unweighted error implies a bound after
tilting by any bounded, nonnegative weight and averaging over the exterior. -/
theorem weightedBoundaryAverage_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Finset V) (hJ : J.Nonempty) (weight q : V → Ω → ℝ) (p M B : ℝ)
    (hW : ∀ a ∈ J, Measurable (weight a)) (hQ : ∀ a ∈ J, Measurable (q a))
    (hWbound : ∀ᵐ ω ∂μ, ∀ a ∈ J, 1 ≤ weight a ω ∧ weight a ω ≤ M)
    (hQbound : ∀ᵐ ω ∂μ, ∀ a ∈ J, 0 ≤ q a ω ∧ q a ω ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hSpatial : ∀ᵐ ω ∂μ, (∑ a ∈ J, |q a ω - p|) ≤ B) :
    |weightedBoundaryAverage μ J weight q - p| ≤ M * B / (J.card : ℝ) := by
  let w : Ω → ℝ := fun ω => ∑ a ∈ J, weight a ω
  let qw : Ω → ℝ := fun ω => ∑ a ∈ J, weight a ω * q a ω
  let error : Ω → ℝ := fun ω => ∑ a ∈ J, weight a ω * (q a ω - p)
  have hw_int : Integrable w μ := by
    refine integrable_finset_sum _ fun a ha => ?_
    refine (integrable_const M).mono' (hW a ha).aestronglyMeasurable ?_
    filter_upwards [hWbound] with ω h
    simpa [Real.norm_eq_abs, abs_of_nonneg ((zero_le_one.trans (h a ha).1))] using (h a ha).2
  have hqw_int : Integrable qw μ := by
    refine integrable_finset_sum _ fun a ha => ?_
    refine (integrable_const M).mono' ((hW a ha).mul (hQ a ha)).aestronglyMeasurable ?_
    filter_upwards [hWbound, hQbound] with ω hWω hQω
    have hWω' := hWω a ha
    have hQω' := hQω a ha
    have ha' := zero_le_one.trans hWω'.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha' hQω'.1)]
    exact (mul_le_mul_of_nonneg_left hQω'.2 ha').trans (by simpa using hWω'.2)
  have herr_eq : error = fun ω => qw ω - w ω * p := by
    funext ω
    simp only [error, qw, w, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have herr_int : Integrable error μ := by
    rw [herr_eq]
    exact hqw_int.sub (hw_int.mul_const _)
  have hden_lb : (J.card : ℝ) ≤ ∫ ω, w ω ∂μ := by
    have hpoint : (fun _ : Ω => (J.card : ℝ)) ≤ᵐ[μ] w := by
      filter_upwards [hWbound] with ω h
      simpa using (Finset.sum_le_sum (s := J) (f := fun _ : V => (1 : ℝ))
        (g := fun a => weight a ω) (fun a ha => (h a ha).1))
    simpa using integral_mono_ae (integrable_const (J.card : ℝ)) hw_int hpoint
  have hcard : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ
  have hden_pos : 0 < ∫ ω, w ω ∂μ := hcard.trans_le hden_lb
  have herr_bound : |∫ ω, error ω ∂μ| ≤ M * B := by
    have hAE : (fun ω => ‖error ω‖) ≤ᵐ[μ] fun _ => M * B := by
      filter_upwards [hWbound, hSpatial] with ω hWω hs
      calc
        ‖error ω‖ ≤ ∑ a ∈ J, ‖weight a ω * (q a ω - p)‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ J, M * |q a ω - p| := by
          apply Finset.sum_le_sum
          intro a ha
          simp only [Real.norm_eq_abs, abs_mul]
          rw [abs_of_nonneg (zero_le_one.trans (hWω a ha).1)]
          exact mul_le_mul_of_nonneg_right (hWω a ha).2 (abs_nonneg _)
        _ = M * (∑ a ∈ J, |q a ω - p|) := by rw [Finset.mul_sum]
        _ ≤ M * B := mul_le_mul_of_nonneg_left hs hM
    calc
      _ ≤ ∫ ω, ‖error ω‖ ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) error
      _ ≤ M * B := by
        simpa using integral_mono_ae herr_int.norm (integrable_const (M * B)) hAE
  change |(∫ ω, qw ω ∂μ) / (∫ ω, w ω ∂μ) - p| ≤ _
  rw [div_sub' hden_pos.ne', abs_div, abs_of_pos hden_pos]
  have heq : (∫ ω, error ω ∂μ) = (∫ ω, qw ω ∂μ) - (∫ ω, w ω ∂μ) * p := by
    rw [herr_eq, integral_sub hqw_int (hw_int.mul_const _), integral_mul_const]
  rw [← heq]
  exact (div_le_div_of_nonneg_right herr_bound hden_pos.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hM hB) hcard hden_lb)

/-- Combining the spatial weighted estimate with the explicit boundary
geometry yields the epsilon-tail bound required for the shared window. -/
theorem weightedBoundaryAverage_error_tendsto_zero
    {d r : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    (weight q : ℕ → Lattice d → Ω → ℝ) (p : ℕ → ℝ) (M K : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hW : ∀ n a, a ∈ trimmedBox d (m n) r → Measurable (weight n a))
    (hQ : ∀ n a, a ∈ trimmedBox d (m n) r → Measurable (q n a))
    (hWbound : ∀ n, ∀ᵐ ω ∂μ, ∀ a ∈ trimmedBox d (m n) r,
      1 ≤ weight n a ω ∧ weight n a ω ≤ M)
    (hQbound : ∀ n, ∀ᵐ ω ∂μ, ∀ a ∈ trimmedBox d (m n) r, 0 ≤ q n a ω ∧ q n a ω ≤ 1)
    (hSpatial : ∀ n, ∀ᵐ ω ∂μ,
      (∑ a ∈ trimmedBox d (m n) r, |q n a ω - p n|) ≤ K * (boxBoundary d (m n)).card) :
    Tendsto (fun n => weightedBoundaryAverage μ (trimmedBox d (m n) r)
      (weight n) (q n) - p n) atTop (𝓝 0) := by
  have hmajor := (boxBoundary_trimmed_fraction_tendsto_zero d r m hm).const_mul (M * K)
  have hmajor' : Tendsto (fun n => M * (K * (boxBoundary d (m n)).card) /
      (trimmedBox d (m n) r).card) atTop (𝓝 0) := by
    simpa [mul_assoc, mul_div_assoc] using hmajor
  apply squeeze_zero_norm'
  · filter_upwards [hm.eventually_ge_atTop (2 * (r + 1) + 1)] with n hn
    have hJ : (trimmedBox d (m n) r).Nonempty := by
      rw [← Finset.card_pos, card_trimmedBox]
      exact pow_pos (by omega) _
    simpa only [Real.norm_eq_abs] using weightedBoundaryAverage_error μ _ hJ (weight n) (q n)
      (p n) M (K * (boxBoundary d (m n)).card) (hW n) (hQ n) (hWbound n) (hQbound n)
      hM (mul_nonneg hK (Nat.cast_nonneg _)) (hSpatial n)
  · exact hmajor'

/-- Average a pointwise compact-field comparison without changing its
single-site coefficient. The same sample weights and shift set are used
for the full pattern and for each of its singleton subpatterns. -/
theorem weightedBoundaryAverage_squeeze
    {I : Type*} [DecidableEq I] (μ : Measure Ω) (J : Finset V)
    (weight : V → Ω → ℝ) (compact fixed : Finset I → V → Ω → ℝ) (S : Finset I) (C : ℝ)
    (hpos : 0 < ∫ ω, ∑ a ∈ J, weight a ω ∂μ)
    (hWL : ∀ U a, a ∈ J → Integrable (fun ω => weight a ω * compact U a ω) μ)
    (hWF : ∀ U a, a ∈ J → Integrable (fun ω => weight a ω * fixed U a ω) μ)
    (hWeight : ∀ᵐ ω ∂μ, ∀ a ∈ J, 0 ≤ weight a ω)
    (hSqueeze : ∀ᵐ ω ∂μ, ∀ a ∈ J, fixed S a ω ≤ compact S a ω ∧
      compact S a ω ≤ fixed S a ω + C * ∑ i ∈ S, (compact {i} a ω - fixed {i} a ω)) :
    weightedBoundaryAverage μ J weight (fixed S) ≤ weightedBoundaryAverage μ J weight (compact S) ∧
    weightedBoundaryAverage μ J weight (compact S) ≤
      weightedBoundaryAverage μ J weight (fixed S) +
        C * ∑ i ∈ S, (weightedBoundaryAverage μ J weight (compact {i}) -
          weightedBoundaryAverage μ J weight (fixed {i})) := by
  let left (T : Finset I) (ω : Ω) := ∑ a ∈ J, weight a ω * fixed T a ω
  let right (T : Finset I) (ω : Ω) := ∑ a ∈ J, weight a ω * compact T a ω
  have hL (U : Finset I) : Integrable (left U) μ :=
    integrable_finset_sum _ (hWF U)
  have hR (U : Finset I) : Integrable (right U) μ :=
    integrable_finset_sum _ (hWL U)
  let correction (ω : Ω) := ∑ i ∈ S, (right {i} ω - left {i} ω)
  have hCorrection : Integrable correction μ :=
    integrable_finset_sum S (fun i _ => (hR {i}).sub (hL {i}))
  have hSqueezeWeighted : ∀ᵐ ω ∂μ, left S ω ≤ right S ω ∧
      right S ω ≤ left S ω + C * correction ω := by
    filter_upwards [hWeight,hSqueeze] with ω h₀ h₁
    exact weightedFiniteComparison J (fun a => weight a ω) h₀
      (fun a U => fixed U a ω) (fun a U => compact U a ω) S C h₁
  have hLow := integral_mono_ae (hL S) (hR S)
    (hSqueezeWeighted.mono (fun _ h => h.1))
  have hUp := integral_mono_ae (hR S) ((hL S).add (hCorrection.const_mul C))
    (hSqueezeWeighted.mono (fun _ h => h.2))
  change (∫ ω, right S ω ∂μ) ≤ (∫ ω, left S ω + C * correction ω ∂μ) at hUp
  have hEq : (∫ ω, left S ω + C * correction ω ∂μ) =
      (∫ ω, left S ω ∂μ) + C * ∑ i ∈ S, ((∫ ω, right {i} ω ∂μ) -
        (∫ ω, left {i} ω ∂μ)) := by
    rw [integral_add (hL S) (hCorrection.const_mul C), integral_const_mul]
    unfold correction
    rw [integral_finset_sum S (f := fun i ω => right {i} ω - left {i} ω)
      (fun i _ => (hR {i}).sub (hL {i}))]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    exact integral_sub (hR {i}) (hL {i})
  rw [hEq] at hUp
  refine ⟨div_le_div_of_nonneg_right hLow hpos.le, ?_⟩
  have hDiv := div_le_div_of_nonneg_right hUp hpos.le
  simpa only [add_div, mul_div_assoc, Finset.sum_div, sub_div] using hDiv

end ArborealGas
