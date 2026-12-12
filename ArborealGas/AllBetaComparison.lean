import ArborealGas.Density

/-!
# Finite-tree patterns from a one-sided pressure estimate

We do not assume that homogeneous singleton probabilities converge at
a fixed field. We keep them at the same volume as the joint probability
and use only their eventual lower bound at small fields.
-/

namespace ArborealGas

open Filter

variable {V : Type*}

/-- At a common mass, radius and volume, the losses per tested singleton
are at most `t` each from the diffuse approximation, the pressure lower
bound and the boundary approximation. The joint event incurs two more
errors of size at most `t`. -/
private theorem pattern_error_of_singletonLower
    {p b a δ : Finset V → ℝ} {o : V} {S : Finset V} {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 < t)
    (hfinite : b S ≤ a S ∧ a S ≤ b S + C * ∑ i ∈ S, (a {i} - b {i}))
    (hboundary : |b S - p S| < t)
    (hboundary₁ : ∀ i ∈ S, |b {i} - p {i}| < t)
    (hdiff : |a S - δ S| < t)
    (hdiff₁ : ∀ i ∈ S, |a {i} - δ {i}| < t)
    (hδ : ∀ i : V, δ {i} = δ {o})
    (hsingleton : ∀ i : V, p {i} = p {o})
    (hlower : δ {o} - t ≤ p {o}) :
    |p S - δ S| < 3 * (C * S.card + 1) * t := by
  have hsum : (∑ i ∈ S, (a {i} - b {i})) ≤ (S.card : ℝ) * (3 * t) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro i hi
    have ha := (abs_lt.mp (hdiff₁ i hi)).2
    have hb := (abs_lt.mp (hboundary₁ i hi)).1
    rw [hδ i] at ha
    rw [hsingleton i] at hb
    linarith only [ha, hb, hlower]
  have hprod := mul_le_mul_of_nonneg_left hsum hC
  have hnonneg : 0 ≤ C * (S.card : ℝ) * t := by positivity
  obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hboundary
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp hdiff
  apply abs_lt.mpr
  constructor
  · linarith only [hfinite.2, hprod, hb₂, ha₁, ht]
  · linarith only [hfinite.1, hb₁, ha₂, hnonneg, ht]

/-- Transfer the weighted squeeze to every finite pattern using only a lower
bound for the torus singleton. Choose the same diffuse field for the joint
test and all its singletons, and then a common volume for all estimates. -/
theorem iteratedApprox_of_singletonLower [DecidableEq V]
    {p : ℝ → ℕ → Finset V → ℝ} {localProb : ℕ → ℕ → Finset V → ℝ}
    {boundaryAvg : ℝ → ℕ → ℕ → ℕ → Finset V → Finset V → ℝ}
    {δ : Finset V → ℝ} (o : V) (C : Finset V → ℝ) (hC : ∀ S, 0 ≤ C S)
    (hfinite : ∀ h, 0 < h → ∀ m, ∃ R, ∀ r ≥ R, ∀ S, ∃ N, ∀ n ≥ N,
      boundaryAvg h m r n S S ≤ localProb m r S ∧
      localProb m r S ≤ boundaryAvg h m r n S S +
        C S * ∑ i ∈ S, (localProb m r {i} - boundaryAvg h m r n S {i}))
    (hboundary : ∀ h, 0 < h → ∀ m r S U, U ⊆ S → ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N,
      |boundaryAvg h m r n S U - p h n U| < ε)
    (hδ : ∀ i : V, δ {i} = δ {o})
    (hdiffuse : DiffuseApprox localProb δ)
    (hsingleton : ∀ h n (i : V), p h n {i} = p h n {o})
    (hlower : ∀ ε > 0, ∃ η > 0, ∀ h, 0 < h → h < η →
      ∃ N, ∀ n ≥ N, δ {o} - ε ≤ p h n {o}) :
    IteratedApprox p δ := by
  intro S ε hε
  let t := ε / (3 * (C S * S.card + 1))
  have hden : 0 < 3 * (C S * S.card + 1) := by
    have := hC S
    positivity
  have ht : 0 < t := div_pos hε hden
  have hscale : 3 * (C S * S.card + 1) * t = ε := mul_div_cancel₀ _ hden.ne'
  obtain ⟨η, hη, hsmall⟩ := hlower t ht
  refine ⟨η, hη, fun h hh hhη => ?_⟩
  let tests := insert S (S.image (fun i : V => ({i} : Finset V)))
  have hS : S ∈ tests := Finset.mem_insert_self _ _
  have hiS (i : V) (hi : i ∈ S) : ({i} : Finset V) ∈ tests :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hmass : ∀ᶠ m in atTop, ∀ U ∈ tests, ∀ᶠ r in atTop,
      |localProb m r U - δ U| < t := by
    rw [eventually_all_finset]
    intro U _
    obtain ⟨M, hM⟩ := hdiffuse U t ht
    exact eventually_atTop.mpr ⟨M, fun m hm => eventually_atTop.mpr (hM m hm)⟩
  obtain ⟨m, hm⟩ := hmass.exists
  obtain ⟨R, hR⟩ := hfinite h hh m
  have hradius : ∀ᶠ r in atTop, ∀ U ∈ tests, |localProb m r U - δ U| < t :=
    (eventually_all_finset tests).mpr hm
  obtain ⟨r, hr, hdiff⟩ := ((eventually_ge_atTop R).and hradius).exists
  have hsing : ∀ᶠ n in atTop, ∀ i ∈ S, |boundaryAvg h m r n S {i} - p h n {i}| < t := by
    rw [eventually_all_finset]
    intro i hi
    exact eventually_atTop.mpr (hboundary h hh m r S {i} (Finset.singleton_subset_iff.mpr hi) t ht)
  apply eventually_atTop.mp
  filter_upwards [eventually_atTop.mpr (hR r hr S),
    eventually_atTop.mpr (hboundary h hh m r S S (Finset.Subset.refl S) t ht),
    hsing, eventually_atTop.mpr (hsmall h hh hhη)] with n hfin hb hb₁ hlo
  exact (pattern_error_of_singletonLower (hC S) ht hfin hb hb₁ (hdiff S hS)
    (fun i hi => hdiff {i} (hiS i hi)) hδ (hsingleton h n) hlo).trans_eq hscale

end ArborealGas
