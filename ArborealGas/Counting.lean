import Mathlib

/-!
# Counting ordered pairs in large boxes

An ergodic state with a positive density of infinite-tree vertices cannot have a finite,
positive number of infinite trees if the probability of sharing an infinite tree decays.

The finite component calculation below uses a single squared-deviation inequality to
combine Cauchy–Schwarz with the one-dimensional Jensen step.
-/

namespace ArborealGas

open scoped BigOperators
open MeasureTheory

private lemma sum_sq_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  simpa [Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

/-- If there are exactly @k@ infinite components, set @masses ω j@ to the fraction of
the box in component @j@. The integrated sum of squared masses is the probability that
two independent uniform sites of the box share an infinite component. -/
theorem clusterMassLowerBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} (masses : Ω → Fin k → ℝ)
    {q : ℝ} (hTotal : Integrable (fun ω => ∑ j, masses ω j) μ)
    (hSquares : Integrable (fun ω => ∑ j, (masses ω j)^2) μ)
    (hMean : (∫ ω, ∑ j, masses ω j ∂μ) = q) :
    q ^ 2 ≤ (k : ℝ) * (∫ ω, ∑ j, (masses ω j) ^ 2 ∂μ) := by
  classical
  have hp (ω : Ω) : 2 * q * (∑ j, masses ω j) - q ^ 2 ≤
      (k : ℝ) * (∑ j, (masses ω j)^2) := by
    have hcs := sum_sq_bound Finset.univ (masses ω)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    nlinarith only [hcs, sq_nonneg ((∑ j, masses ω j) - q)]
  have hLeft : Integrable (fun ω => 2 * q * (∑ j, masses ω j) - q ^ 2) μ :=
    (hTotal.const_mul (2 * q)).sub (integrable_const _)
  have hRight : Integrable (fun ω => (k : ℝ) * (∑ j, (masses ω j)^2)) μ :=
    hSquares.const_mul (k : ℝ)
  have hi := integral_mono hLeft hRight hp
  rw [integral_sub (hTotal.const_mul (2 * q)) (integrable_const _),
    integral_const_mul, integral_const_mul, hMean, integral_const] at hi
  have hUniv : μ.real Set.univ = 1 := measureReal_univ_eq_one
  rw [hUniv, one_smul] at hi
  linarith only [hi]

/-- The normalised count of ordered pairs that satisfy the given nearness criterion. -/
noncomputable def nearFraction {α : Type*} (box : Finset α)
    (near : α → α → Prop) : ℝ := by
  classical
  exact ((box.product box).filter fun p => near p.1 p.2).card /
    ((box.product box).card : ℝ)

/-- The mean over two independent uniform choices from a finite box. -/
noncomputable def boxAverage {α : Type*} (box : Finset α) (same : α → α → ℝ) : ℝ :=
  (∑ p ∈ box.product box, same p.1 p.2) / ((box.product box).card : ℝ)

/-- The fraction of the box whose vertices belong to the given labeled component. -/
noncomputable def boxMass {α : Type*} {k : ℕ} (box : Finset α)
    (label : α → Option (Fin k)) (j : Fin k) : ℝ :=
  ((box.filter fun a => label a = some j).card : ℝ) / (box.card : ℝ)

/-- The indicator that two vertices have the same defined component label. -/
noncomputable def sameLabel {α : Type*} {k : ℕ} (label : α → Option (Fin k))
    (a b : α) : ℝ :=
  if ∃ j, label a = some j ∧ label b = some j then 1 else 0

private def componentHit {α : Type*} {k : ℕ} (label : α → Option (Fin k))
    (a : α) (j : Fin k) : ℝ := if label a = some j then 1 else 0

private lemma sameLabel_eq_sum {α : Type*} {k : ℕ} (label : α → Option (Fin k))
    (a b : α) :
    sameLabel label a b = ∑ j, componentHit label a j * componentHit label b j := by
  unfold sameLabel
  split
  · rename_i h
    obtain ⟨j, haj, hbj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [componentHit, haj, hbj]
    · intro i _ hij
      have hai : label a ≠ some i := by
        rw [haj]
        exact fun h => hij (Option.some.inj h).symm
      simp [componentHit, hai]
    · simp
  · rename_i h
    symm
    apply Finset.sum_eq_zero
    intro j _
    by_cases haj : label a = some j
    · have hbj : label b ≠ some j := fun hb => h ⟨j, haj, hb⟩
      simp [componentHit, hbj]
    · simp [componentHit, haj]

private lemma sum_componentHit {α : Type*} {k : ℕ} (box : Finset α)
    (label : α → Option (Fin k)) (j : Fin k) :
    (∑ a ∈ box, componentHit label a j) =
      ((box.filter fun a => label a = some j).card : ℝ) := by
  simp only [componentHit]
  rw [← Finset.sum_filter]
  simp

/-- The ordered-pair count in a fixed forest equals the sum of squared box masses. -/
theorem boxAverage_sameLabel {α : Type*} {k : ℕ} (box : Finset α)
    (label : α → Option (Fin k)) :
    boxAverage box (sameLabel label) = ∑ j, (boxMass box label j) ^ 2 := by
  classical
  have h_product (j : Fin k) :
      (∑ p ∈ box.product box, componentHit label p.1 j * componentHit label p.2 j) =
        ((box.filter fun a => label a = some j).card : ℝ) ^ 2 := by
    rw [Finset.product_eq_sprod, Finset.sum_product]
    simp only [Prod.fst, Prod.snd]
    rw [← Finset.sum_mul_sum, sum_componentHit, pow_two]
  unfold boxAverage boxMass
  simp_rw [sameLabel_eq_sum]
  rw [Finset.sum_comm, Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← Finset.product_eq_sprod, h_product, div_pow, pow_two (box.card : ℝ)]

/-- The total labeled mass is the fraction of labeled vertices. -/
theorem sum_boxMass {α : Type*} {k : ℕ} (box : Finset α)
    (label : α → Option (Fin k)) :
    (∑ j, boxMass box label j) = (∑ a ∈ box, sameLabel label a a) / (box.card : ℝ) := by
  have h_diag (a : α) : sameLabel label a a = ∑ j, componentHit label a j := by
    rw [sameLabel_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : label a = some j <;> simp [componentHit, h]
  simp_rw [h_diag]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [boxMass, sum_componentHit]

/-- Counting and taking expectations converts constant one-site density into a lower
bound on the box average of the same-component probabilities. -/
theorem boxAverage_lower_of_labels {α Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (box : Finset α) (hbox : box.Nonempty) (label : Ω → α → Option (Fin k))
    {q : ℝ} (same : α → α → ℝ)
    (hInt : ∀ a b, Integrable (fun ω => sameLabel (label ω) a b) μ)
    (hSame : ∀ a b, (∫ ω, sameLabel (label ω) a b ∂μ) = same a b)
    (hDensity : ∀ a, same a a = q) :
    q ^ 2 ≤ (k : ℝ) * boxAverage box same := by
  have hTotal : Integrable (fun ω => ∑ j, boxMass box (label ω) j) μ := by
    simp_rw [sum_boxMass]
    simpa only [div_eq_mul_inv] using
      (integrable_finset_sum box (fun a _ => hInt a a)).mul_const (box.card : ℝ)⁻¹
  have hSquares :
      Integrable (fun ω => ∑ j, (boxMass box (label ω) j) ^ 2) μ := by
    simp_rw [← boxAverage_sameLabel]
    unfold boxAverage
    simpa only [div_eq_mul_inv] using
      (integrable_finset_sum (box.product box) (fun p _ => hInt p.1 p.2)).mul_const
        ((box.product box).card : ℝ)⁻¹
  have hMean : (∫ ω, ∑ j, boxMass box (label ω) j ∂μ) = q := by
    simp_rw [sum_boxMass, div_eq_mul_inv]
    rw [integral_mul_const, integral_finset_sum box (fun a _ => hInt a a)]
    simp_rw [hSame, hDensity]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm (box.card : ℝ) q, mul_assoc,
      mul_inv_cancel₀, mul_one]
    have hpos := Finset.card_pos.mpr hbox
    exact_mod_cast hpos.ne'
  have hMeanSq : (∫ ω, ∑ j, (boxMass box (label ω) j) ^ 2 ∂μ) = boxAverage box same := by
    simp_rw [← boxAverage_sameLabel]
    unfold boxAverage
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_finset_sum (box.product box) (fun p _ => hInt p.1 p.2)]
    simp_rw [hSame]
  rw [← hMeanSq]
  exact clusterMassLowerBound μ (fun ω j => boxMass box (label ω) j) hTotal hSquares hMean

/-- Component labels need only describe the measurable same-component events almost
surely. No measurability of the choice of labels is required. -/
theorem boxAverage_lower_of_ae_labels {α Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (box : Finset α) (hbox : box.Nonempty)
    (label : Ω → α → Option (Fin k)) {q : ℝ} (events : α → α → Set Ω)
    (hMeas : ∀ a b, MeasurableSet (events a b))
    (hLabel : ∀ a b, ∀ᵐ ω ∂μ, (∃ j, label ω a = some j ∧ label ω b = some j) ↔
      ω ∈ events a b)
    (hDensity : ∀ a, μ.real (events a a) = q) :
    q ^ 2 ≤ (k : ℝ) * boxAverage box (fun a b => μ.real (events a b)) := by
  classical
  have hInd (a b : α) : (fun ω => sameLabel (label ω) a b) =ᵐ[μ]
      (events a b).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hLabel a b] with ω hω
    simp [sameLabel, hω, Set.indicator]
  refine boxAverage_lower_of_labels μ box hbox label _ ?_ ?_ hDensity
  · intro a b
    exact ((integrable_const (1 : ℝ)).indicator (hMeas a b)).congr (hInd a b).symm
  · intro a b
    rw [integral_congr_ae (hInd a b), integral_indicator (hMeas a b), setIntegral_const,
      smul_eq_mul, mul_one]

lemma boxAverage_le {α : Type*} (box : Finset α) (hbox : box.Nonempty)
    (same : α → α → ℝ) (hle : ∀ a b, same a b ≤ 1) (near : α → α → Prop)
    (r : ℝ) (hr : 0 ≤ r) (hfar : ∀ a b, ¬ near a b → same a b ≤ r) :
    boxAverage box same ≤ nearFraction box near + r := by
  classical
  have hpos : (0 : ℝ) < ((box.product box).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hbox.product hbox)
  have hsum :
      (∑ p ∈ box.product box, same p.1 p.2) ≤
        ∑ p ∈ box.product box, ((if near p.1 p.2 then 1 else 0) + r) := by
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : near p.1 p.2
    · simp only [hp, if_true]
      linarith only [hle p.1 p.2, hr]
    · simp only [hp, if_false, zero_add]
      exact hfar p.1 p.2 hp
  have hcount : (∑ p ∈ box.product box, (if near p.1 p.2 then (1 : ℝ) else 0)) =
      (((box.product box).filter fun p => near p.1 p.2).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_add_distrib, hcount, Finset.sum_const, nsmul_eq_mul] at hsum
  unfold boxAverage nearFraction
  rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  linarith only [hsum]

/-- Far pairs have small same-component probability. Near pairs occupy an arbitrarily
small fraction of sufficiently large boxes. Together these facts make the average
same-component probability arbitrarily small. -/
theorem boxAveragesSmall {α K : Type*} (boxes : ℕ → Finset α)
    (hbox : ∀ n, (boxes n).Nonempty) (same : α → α → ℝ)
    (hle : ∀ a b, same a b ≤ 1) (near : K → α → α → Prop)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ F, ∀ a b, ¬ near F a b → same a b ≤ ε)
    (hnear : ∀ (F : K) (ε : ℝ), 0 < ε → ∃ n, nearFraction (boxes n) (near F) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ n, boxAverage (boxes n) same < ε := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨F, hF⟩ := hfar (ε / 2) hhalf
  obtain ⟨n, hn⟩ := hnear F (ε / 2) hhalf
  refine ⟨n, ?_⟩
  have h := boxAverage_le (boxes n) (hbox n) same hle (near F) (ε / 2) hhalf.le hF
  linarith only [h, hn]

/-- A positive density and a finite number of components would impose a uniform
positive lower bound on the same-component probability averaged over the boxes. -/
theorem finite_count_impossible {q : ℝ} {k : ℕ} {average : ℕ → ℝ}
    (hq : 0 < q) (hk : 0 < k)
    (hav : ∀ n, q ^ 2 ≤ (k : ℝ) * average n)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, average n < ε) : False := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨n, hn⟩ := hsmall (q ^ 2 / (k : ℝ)) (div_pos (sq_pos_of_pos hq) hk')
  have hup := (lt_div_iff₀ hk').mp hn
  linarith only [hav n, hup]

end ArborealGas
