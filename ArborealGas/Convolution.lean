import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The analytic step in the two-cut argument

A square-summable nonnegative kernel and its translate have an absolutely
convergent scalar product. This scalar product vanishes at infinity. The proof
uses a finite part, where translates tend to zero pointwise, and Cauchy–Schwarz
for the complement, where the untranslated kernel has small square sum.
-/

open Filter
open scoped BigOperators Topology

namespace ArborealGas

variable {Γ : Type*} [AddCommGroup Γ]

/-- The translated scalar product of the Green-function envelope. -/
noncomputable def greenConvolution (g : Γ → ℝ) (x : Γ) : ℝ :=
  ∑' u, g u * g (u - x)

private theorem square_summable_translate {g : Γ → ℝ}
    (hs : Summable (fun u => g u ^ 2)) (x : Γ) :
    Summable (fun u => g (u - x) ^ 2) :=
  (Equiv.addRight (-x)).summable_iff.mpr hs |>.congr (fun u => by simp [sub_eq_add_neg])

private theorem square_tsum_translate (g : Γ → ℝ) (x : Γ) :
    ∑' u, g (u - x) ^ 2 = ∑' u, g u ^ 2 := by
  simpa [sub_eq_add_neg] using (Equiv.addRight (-x)).tsum_eq (fun u => g u ^ 2)

private theorem summable_mul_and_cauchy {ι : Type*} {f g : ι → ℝ}
    (hf : ∀ u, 0 ≤ f u) (hg : ∀ u, 0 ≤ g u)
    (hfs : Summable (fun u => f u ^ 2)) (hgs : Summable (fun u => g u ^ 2)) :
    Summable (fun u => f u * g u) ∧
      (∑' u, f u * g u) ≤ Real.sqrt (∑' u, f u ^ 2) * Real.sqrt (∑' u, g u ^ 2) := by
  have hfs' : Summable (fun u => f u ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two] using hfs
  have hgs' : Summable (fun u => g u ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two] using hgs
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hf hg hfs' hgs'
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

theorem greenConvolution_summable {g : Γ → ℝ}
    (hg : ∀ u, 0 ≤ g u) (hs : Summable (fun u => g u ^ 2)) (x : Γ) :
    Summable (fun u => g u * g (u - x)) :=
  (summable_mul_and_cauchy hg (fun u => hg (u - x)) hs (square_summable_translate hs x)).1

omit [AddCommGroup Γ] in
theorem kernel_tendsto_zero {g : Γ → ℝ}
    (hg : ∀ u, 0 ≤ g u) (hs : Summable (fun u => g u ^ 2)) :
    Tendsto g cofinite (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun u => ha.trans_le (hg u)),
    fun b hb => ?_⟩
  filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const (sq_pos_of_pos hb)]
    with u hu
  exact (sq_lt_sq₀ (hg u) hb.le).1 hu

theorem greenConvolution_tendsto_zero {g : Γ → ℝ}
    (hg : ∀ u, 0 ≤ g u) (hs : Summable (fun u => g u ^ 2)) :
    Tendsto (greenConvolution g) cofinite (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun x => ha.trans_le ?_),
    fun ε hε => ?_⟩
  · exact tsum_nonneg (fun u => mul_nonneg (hg u) (hg (u - x)))
  let total := ∑' u, g u ^ 2
  have htotal : 0 ≤ total := tsum_nonneg (fun u => sq_nonneg (g u))
  let tolerance := (ε / 2) ^ 2 / (total + 1)
  have htolerance : 0 < tolerance := by dsimp [tolerance]; positivity
  have hpartial : Tendsto (fun s : Finset Γ => ∑ u ∈ s, g u ^ 2) atTop (𝓝 total) :=
    hs.hasSum
  obtain ⟨s, hsPartial⟩ := eventually_atTop.1
    (hpartial.eventually_const_lt (show total - tolerance < total by linarith))
  have hpartialLt : total - tolerance < ∑ u ∈ s, g u ^ 2 := hsPartial s le_rfl
  let Outside := {u : Γ // u ∉ (s : Set Γ)}
  let tail := ∑' u : Outside, g u.1 ^ 2
  have hsumSplit : (∑ u ∈ s, g u ^ 2) + tail = total := hs.sum_add_tsum_compl
  have htailLt : tail < tolerance := by linarith
  have htail : 0 ≤ tail := tsum_nonneg (fun u => sq_nonneg (g u.1))
  have hsmallTail : Real.sqrt tail * Real.sqrt total ≤ ε / 2 := by
    have hprod : tail * total ≤ (ε / 2) ^ 2 := calc
      tail * total ≤ tolerance * total := mul_le_mul_of_nonneg_right htailLt.le htotal
      _ ≤ tolerance * (total + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) htolerance.le
      _ = (ε / 2) ^ 2 := div_mul_cancel₀ _ (by positivity)
    rw [← Real.sqrt_mul htail, ← Real.sqrt_sq (show 0 ≤ ε / 2 by positivity)]
    exact Real.sqrt_le_sqrt hprod
  have hpointwise : ∀ u : Γ,
      Tendsto (fun x => g u * g (u - x)) cofinite (𝓝 0) := by
    intro u
    have hinj : Function.Injective (fun x : Γ => u - x) := by
      intro x y h
      exact (sub_right_inj).mp h
    simpa using tendsto_const_nhds.mul ((kernel_tendsto_zero hg hs).comp hinj.tendsto_cofinite)
  have hfinite : Tendsto (fun x => ∑ u ∈ s, g u * g (u - x)) cofinite (𝓝 0) := by
    simpa using tendsto_finset_sum s (fun u _ => hpointwise u)
  filter_upwards [hfinite.eventually_lt_const (show 0 < ε / 2 by positivity)] with x hx
  have htailBound : (∑' u : Outside, g u.1 * g (u.1 - x)) ≤ ε / 2 := by
    have htranslate := square_summable_translate hs x
    let shiftedTail := ∑' u : Outside, g (u.1 - x) ^ 2
    have hsplit : (∑ u ∈ s, g (u - x) ^ 2) + shiftedTail =
        ∑' u, g (u - x) ^ 2 := htranslate.sum_add_tsum_compl
    have hshiftedTail : shiftedTail ≤ total := by
      rw [square_tsum_translate g x] at hsplit
      have hnonneg : 0 ≤ ∑ u ∈ s, g (u - x) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      linarith
    have hcauchy := (summable_mul_and_cauchy (fun u : Outside => hg u.1)
      (fun u : Outside => hg (u.1 - x)) (hs.subtype (s : Set Γ)ᶜ)
      (htranslate.subtype (s : Set Γ)ᶜ)).2
    change (∑' u : Outside, g u.1 * g (u.1 - x)) ≤ Real.sqrt tail * Real.sqrt shiftedTail at hcauchy
    exact hcauchy.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hshiftedTail)
      (Real.sqrt_nonneg tail)).trans hsmallTail)
  have hsplit : (∑ u ∈ s, g u * g (u - x)) +
      (∑' u : Outside, g u.1 * g (u.1 - x)) = greenConvolution g x :=
    (greenConvolution_summable hg hs x).sum_add_tsum_compl
  linarith

theorem sameTree_small_outside {g sameTree : Γ → ℝ} {A B : ℝ}
    (hg : ∀ u, 0 ≤ g u) (hs : Summable (fun u => g u ^ 2))
    (hbound : ∀ x, sameTree x ≤ A * g x + B * greenConvolution g x) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Γ, ∀ x ∉ F, sameTree x < ε := by
  intro ε hε
  classical
  have hzero : Tendsto (fun x => A * g x + B * greenConvolution g x) cofinite (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (kernel_tendsto_zero hg hs)).add
      (tendsto_const_nhds.mul (greenConvolution_tendsto_zero hg hs))
  have hfinite : {x | ¬sameTree x < ε}.Finite := eventually_cofinite.1 <|
    (hzero.eventually_lt_const hε).mono (fun x hx => (hbound x).trans_lt hx)
  exact ⟨hfinite.toFinset, fun x hx => by simpa using hx⟩

/-- The two conditional edge-resampling bounds, followed by the finite-tree
product bound and the sum over all oriented edges. The pair bound includes
the nearest-neighbour shift factor D. -/
theorem cut_bound {Δ : Type*} [Fintype Δ]
    {g finiteConnection infiniteConnection meanPathVertices : Γ → ℝ}
    (twoConnections : Γ → Γ → Δ → ℝ) {β C D : ℝ}
    (hβ : 0 ≤ β)
    (hg : ∀ u, 0 ≤ g u) (hs : Summable (fun u => g u ^ 2))
    (hfinite : ∀ x, finiteConnection x ≤ C * g x)
    (hpairNonneg : ∀ x u step, 0 ≤ twoConnections x u step)
    (hpair : ∀ x u step, twoConnections x u step ≤ C ^ 2 * D * (g u * g (u - x)))
    (hcuts : ∀ x, Summable (fun u => ∑ step, twoConnections x u step) →
      infiniteConnection x ≤ (Fintype.card Δ : ℝ) * β * meanPathVertices x ∧
      meanPathVertices x ≤ finiteConnection x + β * ∑' u, ∑ step, twoConnections x u step) :
    let degree := (Fintype.card Δ : ℝ)
    ∀ x, infiniteConnection x ≤ degree * β * C * g x +
      (degree * β) ^ 2 * (C ^ 2 * D) * greenConvolution g x := by
  intro degree x
  let weight := degree * (C ^ 2 * D)
  have hsumBound (u : Γ) : (∑ step, twoConnections x u step) ≤ weight * (g u * g (u - x)) :=
    calc
      (∑ step, twoConnections x u step) ≤ ∑ _step : Δ, C ^ 2 * D * (g u * g (u - x)) :=
        Finset.sum_le_sum (fun step _ => hpair x u step)
      _ = weight * (g u * g (u - x)) := by simp [weight, degree, mul_assoc]
  have hmajorant : Summable (fun u => weight * (g u * g (u - x))) :=
    (greenConvolution_summable hg hs x).mul_left _
  have hsumNonneg (u) : 0 ≤ ∑ step, twoConnections x u step :=
    Finset.sum_nonneg (fun step _ => hpairNonneg x u step)
  have hsumSummable := Summable.of_nonneg_of_le hsumNonneg hsumBound hmajorant
  have htsumBound : (∑' u, ∑ step, twoConnections x u step) ≤ weight * greenConvolution g x := by
    calc
      _ ≤ ∑' u, weight * (g u * g (u - x)) := hsumSummable.tsum_le_tsum hsumBound hmajorant
      _ = _ := (greenConvolution_summable hg hs x).tsum_mul_left _
  obtain ⟨hcut1, hcut2⟩ := hcuts x hsumSummable
  calc
    infiniteConnection x ≤ (degree * β) * meanPathVertices x := hcut1
    _ ≤ (degree * β) * (finiteConnection x + β * ∑' u, ∑ step, twoConnections x u step) :=
      mul_le_mul_of_nonneg_left hcut2 (by positivity)
    _ ≤ (degree * β) * (C * g x + β * (weight * greenConvolution g x)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (hfinite x) (mul_le_mul_of_nonneg_left htsumBound hβ)) (by positivity)
    _ = _ := by ring

end ArborealGas
