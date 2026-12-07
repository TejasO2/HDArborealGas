import Mathlib

/-!
# Identification of finite-tree probabilities

The positive-field, volume, and diffuse-field limits appear below in
epsilon–tail form. No limit of higher-point functions at fixed field is assumed.
-/

namespace ArborealGas

open Filter MeasureTheory
open scoped Topology

variable {V : Type*} [DecidableEq V]

/-- Approximation as volume tends to infinity before the field tends to zero. -/
def IteratedApprox (p : ℝ → ℕ → Finset V → ℝ) (δ : Finset V → ℝ) : Prop :=
  ∀ S ε, 0 < ε → ∃ η > 0, ∀ h, 0 < h → h < η →
    ∃ N, ∀ n ≥ N, |p h n S - δ S| < ε

/-- The two-sided comparison after taking the diffuse-field limits. -/
def FiniteSetSqueeze (p : ℝ → ℕ → Finset V → ℝ) (δ : Finset V → ℝ)
    (qField : ℝ → ℝ) (qμ : ℝ) (K : Finset V → ℝ) : Prop :=
  ∀ h, 0 < h → ∀ S ε, 0 < ε → ∃ N, ∀ n ≥ N,
    p h n S ≤ δ S + ε ∧ δ S ≤ p h n S + K S * (qμ - qField h) + ε

/-- The small fluctuation of a finitely supported field, as its support
grows and then its total mass grows. Natural masses are sufficient to
recover the limiting probabilities. -/
def DiffuseApprox (localProb : ℕ → ℕ → Finset V → ℝ) (δ : Finset V → ℝ) : Prop :=
  ∀ S ε, 0 < ε → ∃ M, ∀ m ≥ M, ∃ R, ∀ r ≥ R, |localProb m r S - δ S| < ε

private theorem log_remainder {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - Real.log (1 + t) ∧ t - Real.log (1 + t) ≤ t ^ 2 / 2 := by
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity)
  have hu := Real.le_log_one_add_of_nonneg ht
  have hquot : t - t ^ 2 / 2 ≤ 2 * t / (t + 2) := by
    apply (le_div_iff₀ (show 0 < t + 2 by positivity)).mpr
    nlinarith [mul_nonneg ht (sq_nonneg t)]
  constructor <;> linarith

/-- Deterministic normalization estimate for the diffuse field. The
finite classes carry proportions s and the infinite class has proportion
sInf. The error in the logarithm is controlled by the sum of finite squares. -/
theorem diffuseWeight_log_error {ι : Type*} (F : Finset ι)
    (s : ι → ℝ) (sInf mass : ℝ) (hm : 0 ≤ mass) (hInf : 0 ≤ sInf)
    (hs : ∀ C ∈ F, 0 ≤ s C) (hmass : ∑ C ∈ F, s C = 1 - sInf) :
    let W := (1 + mass * sInf) * ∏ C ∈ F, (1 + mass * s C)
    let baseline := Real.log (1 + mass * sInf) + mass * (1 - sInf)
    0 ≤ baseline - Real.log W ∧
      baseline - Real.log W ≤ (mass ^ 2 / 2) * ∑ C ∈ F, (s C) ^ 2 := by
  dsimp only
  have hpInf : 0 < 1 + mass * sInf := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hm hInf)
  have hp (C : ι) (hC : C ∈ F) : 0 < 1 + mass * s C :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hm (hs C hC))
  have hprod : 0 < ∏ C ∈ F, (1 + mass * s C) := Finset.prod_pos hp
  rw [Real.log_mul hpInf.ne' hprod.ne', Real.log_prod _ _ (fun C hC => (hp C hC).ne')]
  rw [add_sub_add_left_eq_sub, ← hmass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg (fun C hC => (log_remainder (mul_nonneg hm (hs C hC))).1)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro C hC
    have h := (log_remainder (mul_nonneg hm (hs C hC))).2
    calc
      _ ≤ (mass * s C) ^ 2 / 2 := h
      _ = _ := by ring

private theorem tiltedExpectation_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w a : Ω → ℝ} (c : ℝ)
    (hw : Integrable w μ) (ha : Integrable a μ)
    (hwa : Integrable (fun ω => w ω * a ω) μ) (hab : ∀ᵐ ω ∂μ, |a ω| ≤ 1) :
    |(∫ ω, w ω * a ω ∂μ) - c * (∫ ω, a ω ∂μ)| ≤ ∫ ω, |w ω - c| ∂μ := by
  have hint := hwa.sub (ha.const_mul c)
  have hdiff := (hw.sub (integrable_const c)).abs
  have heq : (∫ ω, w ω * a ω ∂μ) - c * (∫ ω, a ω ∂μ) =
      ∫ ω, w ω * a ω - c * a ω ∂μ := by
    rw [integral_sub hwa (ha.const_mul c), integral_const_mul]
  rw [heq]
  calc
    _ ≤ ∫ ω, |w ω * a ω - c * a ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := by
      apply integral_mono_ae hint.abs hdiff
      filter_upwards [hab] with ω hω
      change |w ω * a ω - c * a ω| ≤ |w ω - c|
      rw [← sub_mul, abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hω (abs_nonneg (w ω - c))

/-- A diffuse tilt whose normalizer converges in L¹ to a positive constant
does not change the limiting mean of bounded observables. -/
theorem tendsto_tiltedExpectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w a : ℕ → Ω → ℝ) (c m : ℝ)
    (hc : 0 < c)
    (hw : ∀ n, Integrable (w n) μ) (ha : ∀ n, Integrable (a n) μ)
    (hwa : ∀ n, Integrable (fun ω => w n ω * a n ω) μ)
    (hab : ∀ n, ∀ᵐ ω ∂μ, |a n ω| ≤ 1)
    (hwlimit : Tendsto (fun n => ∫ ω, |w n ω - c| ∂μ) atTop (𝓝 0))
    (halimit : Tendsto (fun n => ∫ ω, a n ω ∂μ) atTop (𝓝 m)) :
    Tendsto (fun n => (∫ ω, w n ω * a n ω ∂μ) / (∫ ω, w n ω ∂μ)) atTop (𝓝 m) := by
  have herr : Tendsto (fun n => (∫ ω, w n ω * a n ω ∂μ) - c * (∫ ω, a n ω ∂μ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      tiltedExpectation_error c (hw n) (ha n) (hwa n) (hab n)) hwlimit
  have hden : Tendsto (fun n => ∫ ω, w n ω ∂μ) atTop (𝓝 c) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hwlimit
    have heq : (∫ ω, w n ω ∂μ) - c = ∫ ω, w n ω - c ∂μ := by
      rw [integral_sub (hw n) (integrable_const c)]
      simp
    rw [Real.dist_eq, heq]
    exact abs_integral_le_integral_abs
  have hnum : Tendsto (fun n => ∫ ω, w n ω * a n ω ∂μ) atTop (𝓝 (c * m)) := by
    have hmul : Tendsto (fun n => c * (∫ ω, a n ω ∂μ)) atTop (𝓝 (c * m)) :=
      tendsto_const_nhds.mul halimit
    simpa only [sub_add_cancel, zero_add] using herr.add hmul
  simpa only [mul_div_cancel_left₀ _ hc.ne'] using hnum.div hden hc.ne'

omit [DecidableEq V] in
/-- The normalized diffuse-field limit includes a contribution from
one infinite augmented class. Positive density makes that contribution
vanish when the total field mass grows. -/
theorem diffuseApprox_of_normalizedLimit {localProb : ℕ → ℕ → Finset V → ℝ}
    {δ coefficient : Finset V → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hlimit : ∀ m S ε, 0 < ε → ∃ R, ∀ r ≥ R,
      |localProb m r S - (δ S + coefficient S / (1 + m * θ))| < ε) :
    DiffuseApprox localProb δ := by
  intro S ε he
  have he' : 0 < ε / 2 := by positivity
  have hprod : 0 < (ε / 2) * θ := mul_pos he' hθ
  obtain ⟨M, hM⟩ := exists_nat_gt (|coefficient S| / ((ε / 2) * θ))
  refine ⟨M, fun m hm => ?_⟩
  have hcast : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hM' := (div_lt_iff₀ hprod).mp (hM.trans_le hcast)
  have hden : 0 < 1 + (m : ℝ) * θ := by positivity
  have hsmall : |coefficient S / (1 + (m : ℝ) * θ)| < ε / 2 := by
    rw [abs_div, abs_of_pos hden]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  obtain ⟨R, hR⟩ := hlimit m S (ε / 2) he'
  refine ⟨R, fun r hr => ?_⟩
  have error₁ := abs_lt.mp (hR r hr)
  have error₂ := abs_lt.mp hsmall
  apply abs_lt.mpr
  constructor <;> linarith [error₁.1, error₁.2, error₂.1, error₂.2]

/-- Fixed-field comparison after averaging the random boundary.
Here the diffuse field has total mass m and support radius r. The bound
uses an arbitrary common upper bound B on its singleton probabilities. -/
def CompactFieldComparison (p : ℝ → ℕ → Finset V → ℝ)
    (localProb : ℕ → ℕ → Finset V → ℝ) (qField : ℝ → ℝ)
    (K : Finset V → ℝ) : Prop :=
  ∀ h, 0 < h → ∀ m, ∃ R, ∀ r ≥ R, ∀ S B,
    (∀ i ∈ S, localProb m r {i} ≤ B) →
    ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N,
      p h n S ≤ localProb m r S + ε ∧
        localProb m r S ≤ p h n S + K S * (B - qField h) + ε

private theorem eventualAll {κ : Type*} [DecidableEq κ] (F : Finset κ)
    (P : κ → ℕ → Prop) :
    (∀ i ∈ F, ∃ N, ∀ n ≥ N, P i n) → ∃ N, ∀ n ≥ N, ∀ i ∈ F, P i n := by
  induction F using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨0, by simp⟩
  | @insert a F ha ih =>
      intro h
      obtain ⟨A, hA⟩ := h a (Finset.mem_insert_self a F)
      obtain ⟨B, hB⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      refine ⟨max A B, fun n hn i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with heq | hi
      · subst i
        exact hA n ((le_max_left A B).trans hn)
      · exact hB n ((le_max_right A B).trans hn) i hi

omit [DecidableEq V] in
/-- A comparison of conditional probabilities may be averaged after
multiplication by a nonnegative normalization. The weights may depend
on both the exterior partition and the translation. -/
theorem weightedFiniteComparison {ι : Type*} (J : Finset ι)
    (weight : ι → ℝ) (hweight : ∀ a ∈ J, 0 ≤ weight a)
    (periodic localProb : ι → Finset V → ℝ) (S : Finset V) (C : ℝ)
    (hcomparison : ∀ a ∈ J, periodic a S ≤ localProb a S ∧
      localProb a S ≤ periodic a S + C * ∑ i ∈ S, (localProb a {i} - periodic a {i})) :
    let avg (p : ι → Finset V → ℝ) (F : Finset V) := ∑ a ∈ J, weight a * p a F
    avg periodic S ≤ avg localProb S ∧
      avg localProb S ≤ avg periodic S + C * ∑ i ∈ S, (avg localProb {i} - avg periodic {i}) := by
  dsimp only
  constructor
  · exact Finset.sum_le_sum
      (fun a ha => mul_le_mul_of_nonneg_left (hcomparison a ha).1 (hweight a ha))
  · calc
      (∑ a ∈ J, weight a * localProb a S)
          ≤ ∑ a ∈ J, weight a *
              (periodic a S + C * ∑ i ∈ S, (localProb a {i} - periodic a {i})) :=
            Finset.sum_le_sum
              (fun a ha => mul_le_mul_of_nonneg_left (hcomparison a ha).2 (hweight a ha))
      _ = (∑ a ∈ J, weight a * periodic a S) +
          ∑ a ∈ J, weight a * (C * ∑ i ∈ S, (localProb a {i} - periodic a {i})) := by
            simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ a ∈ J, weight a * periodic a S) +
          C * ∑ i ∈ S, ((∑ a ∈ J, weight a * localProb a {i}) -
            ∑ a ∈ J, weight a * periodic a {i}) := by
            congr 1
            calc
              _ = C * ∑ a ∈ J, ∑ i ∈ S, weight a * (localProb a {i} - periodic a {i}) := by
                simp only [Finset.mul_sum, mul_assoc]
                apply Finset.sum_congr rfl
                intro a _
                apply Finset.sum_congr rfl
                intro i hi
                ring
              _ = _ := by
                rw [Finset.sum_comm]
                simp only [mul_sub, Finset.sum_sub_distrib]

/-- If the normalized average of quotient probabilities approaches the
periodic probabilities, the weighted comparison survives the volume
limit. The compact-field probabilities are already exact by local resampling. -/
theorem compactFieldComparison_of_weightedAverages
    {p : ℝ → ℕ → Finset V → ℝ} {localProb : ℕ → ℕ → Finset V → ℝ}
    {boundaryAvg : ℝ → ℕ → ℕ → ℕ → Finset V → Finset V → ℝ} {qField : ℝ → ℝ}
    (C : Finset V → ℝ) (hC : ∀ S, 0 ≤ C S)
    (hfinite : ∀ h, 0 < h → ∀ m, ∃ R, ∀ r ≥ R, ∀ S, ∃ N, ∀ n ≥ N,
      boundaryAvg h m r n S S ≤ localProb m r S ∧
      localProb m r S ≤ boundaryAvg h m r n S S +
        C S * ∑ i ∈ S, (localProb m r {i} - boundaryAvg h m r n S {i}))
    (hboundary : ∀ h, 0 < h → ∀ m r S U, U ⊆ S → ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N,
      |boundaryAvg h m r n S U - p h n U| < ε)
    (hsingleton : ∀ h, 0 < h → ∀ i : V, ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N,
      |p h n {i} - qField h| < ε) :
    CompactFieldComparison p localProb qField (fun S => C S * S.card) := by
  intro h hh m
  obtain ⟨R, hR⟩ := hfinite h hh m
  refine ⟨R, fun r hr S B hB ε he => ?_⟩
  let K : ℝ := C S * S.card
  let t := ε / (2 * (K + 1))
  have hK : 0 ≤ K := mul_nonneg (hC S) (Nat.cast_nonneg _)
  have hden : 0 < 2 * (K + 1) := by positivity
  have ht : 0 < t := div_pos he hden
  have hscale : 2 * t * (K + 1) = ε := by
    calc
      2 * t * (K + 1) = t * (2 * (K + 1)) := by ring
      _ = ε := div_mul_cancel₀ _ hden.ne'
  obtain ⟨A, hA⟩ := hR r hr S
  obtain ⟨D, hD⟩ := hboundary h hh m r S S (Finset.Subset.refl S) t ht
  obtain ⟨E, hE⟩ := eventualAll S
    (fun i n => |boundaryAvg h m r n S {i} - qField h| < 2 * t) (by
      intro i hi
      obtain ⟨P, hP⟩ := hboundary h hh m r S {i} (Finset.singleton_subset_iff.mpr hi) t ht
      obtain ⟨Q, hQ⟩ := hsingleton h hh i t ht
      refine ⟨max P Q, fun n hn => ?_⟩
      have ep := abs_lt.mp (hP n ((le_max_left P Q).trans hn))
      have eq := abs_lt.mp (hQ n ((le_max_right P Q).trans hn))
      apply abs_lt.mpr
      constructor <;> linarith [ep.1, ep.2, eq.1, eq.2])
  refine ⟨max A (max D E), fun n hn => ?_⟩
  have hnA := (le_max_left A (max D E)).trans hn
  have hnDE := (le_max_right A (max D E)).trans hn
  have hnD := (le_max_left D E).trans hnDE
  have hnE := (le_max_right D E).trans hnDE
  have protocol := hA n hnA
  have es := abs_lt.mp (hD n hnD)
  have hsum : (∑ i ∈ S, (localProb m r {i} - boundaryAvg h m r n S {i})) ≤
      (S.card : ℝ) * (B - qField h + 2 * t) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i hi => by
      have ei := (abs_lt.mp (hE n hnE i hi)).1
      linarith [hB i hi])
  have hupper := mul_le_mul_of_nonneg_left hsum (hC S)
  have hKt : 0 ≤ K * t := mul_nonneg hK ht.le
  change p h n S ≤ localProb m r S + ε ∧
    localProb m r S ≤ p h n S + K * (B - qField h) + ε
  constructor
  · nlinarith [protocol.1, es.1]
  · calc
      localProb m r S ≤ boundaryAvg h m r n S S +
          C S * ∑ i ∈ S, (localProb m r {i} - boundaryAvg h m r n S {i}) := protocol.2
      _ ≤ boundaryAvg h m r n S S + K * (B - qField h + 2 * t) := by
        simpa [K, mul_assoc] using add_le_add_left hupper (boundaryAvg h m r n S S)
      _ ≤ p h n S + K * (B - qField h) + ε := by nlinarith [es.2]

/-- The fixed-field comparison applies along the diffuse limit. Choosing
the mass and radius first lets all designated sites use the same field. -/
theorem finiteSetSqueeze_of_diffuse {p : ℝ → ℕ → Finset V → ℝ}
    {localProb : ℕ → ℕ → Finset V → ℝ} {δ : Finset V → ℝ} {qField : ℝ → ℝ}
    {qμ : ℝ} {K : Finset V → ℝ}
    (hK : ∀ S, 0 ≤ K S) (hδ : ∀ i : V, δ {i} = qμ)
    (hdiffuse : DiffuseApprox localProb δ)
    (hcompact : CompactFieldComparison p localProb qField K) :
    FiniteSetSqueeze p δ qField qμ K := by
  intro h hh S ε he
  let t := ε / (K S + 2)
  have hden : 0 < K S + 2 := by linarith [hK S]
  have ht : 0 < t := div_pos he hden
  have hscale : t * (K S + 2) = ε := by
    dsimp [t]
    field_simp
  let tests := insert S (S.image (fun i : V => ({i} : Finset V)))
  have htest : S ∈ tests := Finset.mem_insert_self _ _
  have hsingleton (i : V) (hi : i ∈ S) : ({i} : Finset V) ∈ tests :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  obtain ⟨M, hM⟩ := eventualAll tests
    (fun F m => ∃ R, ∀ r ≥ R, |localProb m r F - δ F| < t)
    (fun F _ => hdiffuse F t ht)
  obtain ⟨A, hA⟩ := eventualAll tests
    (fun F r => |localProb M r F - δ F| < t) (hM M le_rfl)
  obtain ⟨B, hB⟩ := hcompact h hh M
  let r := max A B
  have hnear : |localProb M r S - δ S| < t :=
    hA r (le_max_left _ _) S htest
  have hnear_single (i : V) (hi : i ∈ S) : localProb M r {i} ≤ qμ + t := by
    have hbound := (abs_lt.mp (hA r (le_max_left _ _) {i} (hsingleton i hi))).2
    rw [hδ i] at hbound
    linarith
  obtain ⟨N, hN⟩ :=
    hB r (le_max_right _ _) S (qμ + t) hnear_single t ht
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hupper, hlower⟩ := hN n hn
  have hprod : 0 ≤ K S * t := mul_nonneg (hK S) ht.le
  have hnear₁ := (abs_lt.mp hnear).1
  have hnear₂ := (abs_lt.mp hnear).2
  constructor <;> nlinarith

private theorem le_of_le_add_every_pos {x y : ℝ}
    (h : ∀ ε, 0 < ε → x ≤ y + ε) : x ≤ y := by
  by_contra! hxy
  have h' := h ((x - y) / 2) (by linarith)
  linarith

omit [DecidableEq V] in
/-- A scalar pressure bound and a single-site comparison determine the density
and remove the discrepancy at every finite test set. -/
theorem identifyFiniteSets (p : ℝ → ℕ → Finset V → ℝ) (δ : Finset V → ℝ)
    (qField : ℝ → ℝ) (q qμ : ℝ) (o : V) (K : Finset V → ℝ)
    (hK : ∀ S, 0 ≤ K S) (hpressure : qμ ≤ q)
    (hq : ∀ ε > 0, ∃ η > 0, ∀ h, 0 < h → h < η → |qField h - q| < ε)
    (hδ : δ {o} = qμ)
    (hp : ∀ h > 0, ∀ ε > 0, ∃ N, ∀ n ≥ N, |p h n {o} - qField h| < ε)
    (hsqueeze : FiniteSetSqueeze p δ qField qμ K) :
    qμ = q ∧ IteratedApprox p δ := by
  have hfield_le (h : ℝ) (hh : 0 < h) : qField h ≤ qμ := by
    apply le_of_le_add_every_pos
    intro ε he
    have he' : 0 < ε / 2 := by positivity
    obtain ⟨N, hN⟩ := hp h hh (ε / 2) he'
    obtain ⟨M, hM⟩ := hsqueeze h hh {o} (ε / 2) he'
    have hvol := (abs_lt.mp (hN (max N M) (le_max_left _ _))).1
    have hcomp := (hM (max N M) (le_max_right _ _)).1
    rw [hδ] at hcomp
    linarith
  have hreverse : q ≤ qμ := by
    apply le_of_le_add_every_pos
    intro ε he
    obtain ⟨η, hη, hnear⟩ := hq ε he
    have hsmall : 0 < η / 2 := by positivity
    have hnear' := (abs_lt.mp (hnear (η / 2) hsmall (by linarith))).1
    linarith [hfield_le (η / 2) hsmall]
  have hqeq : qμ = q := le_antisymm hpressure hreverse
  refine ⟨hqeq, ?_⟩
  intro S ε he
  let t := ε / (K S + 2)
  have hden : 0 < K S + 2 := by linarith [hK S]
  have ht : 0 < t := div_pos he hden
  have hscale : t * (K S + 2) = ε := by
    dsimp [t]
    field_simp
  have herror : K S * t + t < ε := by nlinarith
  obtain ⟨η, hη, hnear⟩ := hq t ht
  refine ⟨η, hη, ?_⟩
  intro h hh hh'
  have hnear' := (abs_lt.mp (hnear h hh hh')).1
  obtain ⟨N, hN⟩ := hsqueeze h hh S t ht
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hupper, hlower⟩ := hN n hn
  rw [hqeq] at hlower
  have hmul : K S * (q - qField h) ≤ K S * t :=
    mul_le_mul_of_nonneg_left (by linarith) (hK S)
  apply abs_lt.mpr
  constructor
  · linarith
  · have := mul_nonneg (hK S) ht.le
    linarith

omit [DecidableEq V] in
/-- The periodic approximants have at most one limiting finite-set law. -/
theorem eq_of_iteratedApprox {p : ℝ → ℕ → Finset V → ℝ}
    {δ₁ δ₂ : Finset V → ℝ} (h₁ : IteratedApprox p δ₁) (h₂ : IteratedApprox p δ₂) :
    δ₁ = δ₂ := by
  funext S
  apply le_antisymm <;> apply le_of_le_add_every_pos
  all_goals
    intro ε he
    have he' : 0 < ε / 2 := by positivity
    obtain ⟨a, ha, ha'⟩ := h₁ S (ε / 2) he'
    obtain ⟨b, hb, hb'⟩ := h₂ S (ε / 2) he'
    let h := min a b / 2
    have hh : 0 < h := div_pos (lt_min ha hb) (by norm_num)
    have hh₀ : h < min a b := by dsimp [h] at hh ⊢; linarith
    obtain ⟨N, hN⟩ := ha' h hh (hh₀.trans_le (min_le_left _ _))
    obtain ⟨M, hM⟩ := hb' h hh (hh₀.trans_le (min_le_right _ _))
    have H₁ := abs_lt.mp (hN (max N M) (le_max_left _ _))
    have H₂ := abs_lt.mp (hM (max N M) (le_max_right _ _))
    linarith [H₁.1, H₁.2, H₂.1, H₂.2]

/-- Disjoint-set negative dependence passes to the identified finite-set law. -/
theorem disjointSetProduct {p : ℝ → ℕ → Finset V → ℝ} {δ : Finset V → ℝ}
    (hp : ∀ h n S, 0 ≤ p h n S ∧ p h n S ≤ 1)
    (hδ : ∀ S, 0 ≤ δ S ∧ δ S ≤ 1)
    (happrox : IteratedApprox p δ)
    (hproduct : ∀ U W, Disjoint U W → ∀ h > 0, ∃ N, ∀ n ≥ N,
      p h n (U ∪ W) ≤ p h n U * p h n W)
    (U W : Finset V) (hUW : Disjoint U W) :
    δ (U ∪ W) ≤ δ U * δ W := by
  apply le_of_le_add_every_pos
  intro ε he
  let t := ε / 3
  have ht : 0 < t := div_pos he (by norm_num)
  obtain ⟨a, ha, ha'⟩ := happrox U t ht
  obtain ⟨b, hb, hb'⟩ := happrox W t ht
  obtain ⟨c, hc, hc'⟩ := happrox (U ∪ W) t ht
  let h := min a (min b c) / 2
  have hh : 0 < h := div_pos (lt_min ha (lt_min hb hc)) (by norm_num)
  have hh₀ : h < min a (min b c) := by dsimp [h] at hh ⊢; linarith
  have hha := hh₀.trans_le (min_le_left _ _)
  have hhb := (hh₀.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hhc := (hh₀.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨A, hA⟩ := ha' h hh hha
  obtain ⟨B, hB⟩ := hb' h hh hhb
  obtain ⟨C, hC⟩ := hc' h hh hhc
  obtain ⟨D, hD⟩ := hproduct U W hUW h hh
  let n := max (max A B) (max C D)
  have hnA : A ≤ n := (le_max_left A B).trans (le_max_left _ _)
  have hnB : B ≤ n := (le_max_right A B).trans (le_max_left _ _)
  have hnC : C ≤ n := (le_max_left C D).trans (le_max_right _ _)
  have hnD : D ≤ n := (le_max_right C D).trans (le_max_right _ _)
  have hU : p h n U ≤ δ U + t := by
    linarith [(abs_lt.mp (hA n hnA)).2]
  have hW : p h n W ≤ δ W + t := by
    linarith [(abs_lt.mp (hB n hnB)).2]
  have hU' := mul_le_mul_of_nonneg_right hU (hp h n W).1
  have hW' := mul_le_mul_of_nonneg_left hW (hδ U).1
  have htermU := mul_le_mul_of_nonneg_left (hp h n W).2 (le_of_lt ht)
  have htermW := mul_le_mul_of_nonneg_right (hδ U).2 (le_of_lt ht)
  have hbound := (abs_lt.mp (hC n hnC)).1
  have hprod : p h n U * p h n W ≤ δ U * δ W + 2 * t := by
    nlinarith only [hU', hW', htermU, htermW]
  dsimp [t] at hbound hprod
  linarith [hD n hnD]

end ArborealGas
