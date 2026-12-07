import ArborealGas.Convolution
import ArborealGas.LatticeKernel

/-!
# A quantitative lattice convolution bound

We bound radial sums by covering with dyadic balls. A ball of radius r has at most
(3r)^d sites for r ≥ 1. Summing over shrinking balls gives the truncated mass
estimate. Summing over expanding balls gives the estimate for the square tail.
-/

namespace ArborealGas

open scoped BigOperators

private noncomputable def radialBall (d : ℕ) (r : ℝ) : Finset (Fin d → ℤ) :=
  if 1 ≤ r then Fintype.piFinset (fun _ : Fin d => Finset.Icc (-⌊r⌋) ⌊r⌋) else ∅

private theorem mem_radialBall {d : ℕ} (u : Fin d → ℤ) {r : ℝ} (hu : 1 + ‖u‖ ≤ r) :
    u ∈ radialBall d r := by
  have hr : 1 ≤ r := by linarith [norm_nonneg u]
  rw [radialBall, if_pos hr]
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : |u i| ≤ ⌊r⌋ := by
    apply Int.le_floor.mpr
    rw [Int.cast_abs, ← Int.norm_eq_abs]
    exact (norm_le_pi_norm u i).trans (by linarith)
  exact Finset.mem_Icc.mpr (abs_le.mp hi)

private theorem card_radialBall_le (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ((radialBall d r).card : ℝ) ≤ (3 * r) ^ d := by
  unfold radialBall
  split_ifs with h
  · rw [Fintype.card_piFinset_const, Nat.cast_pow, Int.card_Icc]
    have hfloor : 0 ≤ ⌊r⌋ := Int.le_floor.mpr (by exact_mod_cast hr.le)
    have hnat : (0 : ℤ) ≤ ⌊r⌋ + 1 - -⌊r⌋ := by omega
    have hcast : (((⌊r⌋ + 1 - -⌊r⌋).toNat : ℕ) : ℝ) = 2 * (⌊r⌋ : ℝ) + 1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnat]
      push_cast
      ring
    rw [hcast]
    apply pow_le_pow_left₀ (by exact_mod_cast (show (0 : ℤ) ≤ 2 * ⌊r⌋ + 1 by omega))
    linarith [Int.floor_le r]
  · simp
    positivity

private theorem summable_cover_bound {α : Type*} (s : ℕ → Finset α) (w major : ℕ → ℝ)
    (f : α → ℝ) (hw : ∀ n, 0 ≤ w n) (hf : ∀ u, 0 ≤ f u)
    (hmajor : Summable major) (hcard : ∀ n, (s n).card * w n ≤ major n)
    (hcover : ∀ u, f u = 0 ∨ ∃ n, u ∈ s n ∧ f u ≤ w n) :
    Summable f ∧ (∑' u, f u) ≤ ∑' n, major n := by
  classical
  have hsum (T : Finset α) : (∑ u ∈ T, f u) ≤ ∑' n, major n := by
    let U := T.filter (fun u => f u ≠ 0)
    have hcoverU (u : U) : ∃ n, (u : α) ∈ s n ∧ f u ≤ w n :=
      (hcover u).resolve_left ((Finset.mem_filter.mp u.property).2)
    let index (u : U) : ℕ := Classical.choose (hcoverU u)
    let J := U.attach.image index
    let a (n : ℕ) (u : α) : ℝ := if u ∈ s n then w n else 0
    have ha (n : ℕ) (u : α) : 0 ≤ a n u := by
      by_cases h : u ∈ s n <;> simp [a, h, hw]
    have hpoint (u : α) (hu : u ∈ T) : f u ≤ ∑ n ∈ J, a n u := by
      by_cases h0 : f u = 0
      · rw [h0]
        exact Finset.sum_nonneg (fun n _ => ha n u)
      · let v : U := ⟨u, Finset.mem_filter.mpr ⟨hu, h0⟩⟩
        have hidx : index v ∈ J := Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩
        have h := Classical.choose_spec (hcoverU v)
        change u ∈ s (index v) ∧ f u ≤ w (index v) at h
        apply le_trans h.2
        have hOne : a (index v) u ≤ ∑ n ∈ J, a n u :=
          Finset.single_le_sum (fun n _ => ha n u) hidx
        simpa [a, h.1] using hOne
    calc
      _ ≤ ∑ u ∈ T, ∑ n ∈ J, a n u := Finset.sum_le_sum hpoint
      _ = ∑ n ∈ J, ∑ u ∈ T, a n u := Finset.sum_comm
      _ ≤ ∑ n ∈ J, major n := by
        apply Finset.sum_le_sum
        intro n _
        apply le_trans _ (hcard n)
        dsimp [a]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hw n)
        exact_mod_cast Finset.card_le_card (show T.filter (fun u => u ∈ s n) ⊆ s n from
          fun u hu => (Finset.mem_filter.mp hu).2)
      _ ≤ _ := hmajor.sum_le_tsum J (fun n _ => (mul_nonneg (Nat.cast_nonneg _) (hw n)).trans (hcard n))
  have hfs := summable_of_sum_le hf hsum
  exact ⟨hfs, hfs.tsum_le_of_sum_le hsum⟩

private theorem dyadic_radial_bound {d : ℕ} {r q p D : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hdecay : q ^ ((d : ℝ) + p) < 1) (hD : 0 ≤ D) (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ u, 0 ≤ f u)
    (hcover : ∀ u, f u = 0 ∨ ∃ n : ℕ, 1 + ‖u‖ ≤ r * q ^ n ∧
      f u ≤ D * (r * q ^ n) ^ p) :
    Summable f ∧ (∑' u, f u) ≤
      (3 : ℝ) ^ d * D * r ^ ((d : ℝ) + p) / (1 - q ^ ((d : ℝ) + p)) := by
  let ratio := q ^ ((d : ℝ) + p)
  let K := (3 : ℝ) ^ d * D * r ^ ((d : ℝ) + p)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hratio : 0 ≤ ratio := by dsimp [ratio]; positivity
  have hg := summable_geometric_of_lt_one hratio hdecay
  let R (n : ℕ) := r * q ^ n
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hweight (n : ℕ) : 0 ≤ D * (R n) ^ p := by positivity
  have hcard (n : ℕ) : (radialBall d (R n)).card * (D * (R n) ^ p) ≤ K * ratio ^ n := calc
    _ ≤ (3 * R n) ^ d * (D * (R n) ^ p) :=
      mul_le_mul_of_nonneg_right (card_radialBall_le d (hR n)) (hweight n)
    _ = K * ratio ^ n := by
      rw [mul_pow, ← Real.rpow_natCast (R n) d, mul_assoc, mul_left_comm ((R n) ^ (d : ℝ)),
        ← mul_assoc ((3 : ℝ) ^ d) D, ← Real.rpow_add (hR n)]
      dsimp [K, R, ratio]
      rw [Real.mul_rpow hr.le (by positivity : 0 ≤ q ^ n),
        ← Real.rpow_natCast_mul hq.le, mul_comm (n : ℝ),
        Real.rpow_mul_natCast hq.le, mul_assoc]
      ring
  have H := summable_cover_bound (fun n => radialBall d (R n)) (fun n => D * (R n) ^ p)
    (fun n => K * ratio ^ n) f hweight hf (hg.mul_left K) hcard (fun u => by
      rcases hcover u with hu | ⟨n, hn, hfn⟩
      · exact Or.inl hu
      · exact Or.inr ⟨n, mem_radialBall u hn, hfn⟩)
  refine ⟨H.1, H.2.trans_eq ?_⟩
  rw [hg.tsum_mul_left, tsum_geometric_of_lt_one hratio hdecay, ← div_eq_mul_inv]

private theorem rpow_div_two {a : ℝ} (ha : 0 ≤ a) (p : ℝ) :
    (a / 2) ^ p = (2 : ℝ) ^ (-p) * a ^ p := by
  rw [Real.div_rpow ha (by norm_num), div_eq_mul_inv, mul_comm,
    Real.rpow_neg (by norm_num)]

private theorem shrinking_scale {t r : ℝ} (ht : 0 < t) (hr : t ≤ r) :
    ∃ n : ℕ, (r * (1 / 2 : ℝ) ^ n) / 2 < t ∧ t ≤ r * (1 / 2 : ℝ) ^ n := by
  classical
  have hex : ∃ n : ℕ, (r * (1 / 2 : ℝ) ^ n) / 2 < t := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / t) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨n, ?_⟩
    have hn' := (div_lt_iff₀ ht).mp hn
    have hlt : r / (2 : ℝ) ^ n < t := by
      apply (div_lt_iff₀ (by positivity)).mpr
      simpa [mul_comm] using hn'
    rw [one_div_pow, mul_one_div]
    linarith
  let n := Nat.find hex
  refine ⟨n, Nat.find_spec hex, ?_⟩
  cases h : n with
  | zero => simpa using hr
  | succ k =>
    have hmin := Nat.find_min hex (show k < n by omega)
    rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
    exact le_of_not_gt hmin

private theorem expanding_scale {t r : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    ∃ n : ℕ, (r * (2 : ℝ) ^ n) / 2 ≤ t ∧ t ≤ r * (2 : ℝ) ^ n := by
  classical
  have hex : ∃ n : ℕ, t ≤ r * (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / r) (show (1 : ℝ) < 2 by norm_num)
    exact ⟨n, (by simpa [mul_comm] using ((div_lt_iff₀ hr).mp hn).le)⟩
  let n := Nat.find hex
  refine ⟨n, ?_, Nat.find_spec hex⟩
  cases h : n with
  | zero => simp; linarith
  | succ k =>
    have hmin := Nat.find_min hex (show k < n by omega)
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (lt_of_not_ge hmin).le

private noncomputable def innerRadial {d : ℕ} (r p : ℝ) (u : Fin d → ℤ) : ℝ :=
  if 1 + ‖u‖ ≤ r then (1 + ‖u‖) ^ p else 0

private noncomputable def outerRadial {d : ℕ} (r p : ℝ) (u : Fin d → ℤ) : ℝ :=
  if r ≤ 1 + ‖u‖ then (1 + ‖u‖) ^ p else 0

private theorem innerRadial_bound {d : ℕ} {p : ℝ} (hp : p ≤ 0) (hdp : 0 < (d : ℝ) + p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r →
      Summable (@innerRadial d r p) ∧ (∑' u, @innerRadial d r p u) ≤ C * r ^ ((d : ℝ) + p) := by
  have hdecay : (1 / 2 : ℝ) ^ ((d : ℝ) + p) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hdp
  let C := (3 : ℝ) ^ d * (2 : ℝ) ^ (-p) / (1 - (1 / 2 : ℝ) ^ ((d : ℝ) + p))
  have hC : 0 ≤ C := div_nonneg (by positivity) (sub_nonneg.mpr hdecay.le)
  refine ⟨C, hC, fun {r} hr => ?_⟩
  have H := dyadic_radial_bound (d := d) (q := 1 / 2) hr (by norm_num) hdecay
    (show 0 ≤ (2 : ℝ) ^ (-p) by positivity) (@innerRadial d r p) (fun u => by
      unfold innerRadial
      split_ifs <;> positivity) (fun u => by
    by_cases hu : 1 + ‖u‖ ≤ r
    · obtain ⟨n, hnlo, hnhi⟩ := shrinking_scale (by positivity : 0 < 1 + ‖u‖) hu
      refine Or.inr ⟨n, hnhi, ?_⟩
      rw [innerRadial, if_pos hu, ← rpow_div_two (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hnlo.le hp
    · exact Or.inl (by simp [innerRadial, hu]))
  refine ⟨H.1, H.2.trans_eq ?_⟩
  dsimp [C]
  ring

private theorem outerRadial_bound {d : ℕ} {p : ℝ} (hdp : (d : ℝ) + p < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r →
      Summable (@outerRadial d r p) ∧ (∑' u, @outerRadial d r p u) ≤ C * r ^ ((d : ℝ) + p) := by
  have hdecay : (2 : ℝ) ^ ((d : ℝ) + p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hdp
  let C := (3 : ℝ) ^ d * (2 : ℝ) ^ (-p) / (1 - (2 : ℝ) ^ ((d : ℝ) + p))
  have hC : 0 ≤ C := div_nonneg (by positivity) (sub_nonneg.mpr hdecay.le)
  refine ⟨C, hC, fun {r} hr => ?_⟩
  have H := dyadic_radial_bound (d := d) (q := 2) hr (by norm_num) hdecay
    (show 0 ≤ (2 : ℝ) ^ (-p) by positivity) (@outerRadial d r p) (fun u => by
      unfold outerRadial
      split_ifs <;> positivity) (fun u => by
    by_cases hu : r ≤ 1 + ‖u‖
    · obtain ⟨n, hnlo, hnhi⟩ := expanding_scale hr hu
      refine Or.inr ⟨n, hnhi, ?_⟩
      rw [outerRadial, if_pos hu, ← rpow_div_two (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hnlo (by
        linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])
    · exact Or.inl (by simp [outerRadial, hu]))
  refine ⟨H.1, H.2.trans_eq ?_⟩
  dsimp [C]
  ring

/-- The convolution of two lattice Green-function envelopes is bounded by the
corresponding fourth-order envelope in every dimension at least five. -/
theorem latticeKernel_convolution_le {d : ℕ} (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℤ,
      greenConvolution latticeKernel x ≤ C * (1 + ‖x‖) ^ (4 - (d : ℝ)) := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  let p : ℝ := 2 - (d : ℝ)
  have hp : p ≤ 0 := by dsimp [p]; linarith
  have hin : 0 < (d : ℝ) + p := by dsimp [p]; linarith
  have hout : (d : ℝ) + 2 * p < 0 := by dsimp [p]; linarith
  obtain ⟨A, hA, hInner⟩ := innerRadial_bound (d := d) hp hin
  obtain ⟨B, hB, hOuter⟩ := outerRadial_bound (d := d) hout
  let K := (2 : ℝ) ^ (-p)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := 2 * K * A * (3 : ℝ) ^ ((d : ℝ) + p) + K * B * (2 : ℝ) ^ ((d : ℝ) + 2 * p)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x => ?_⟩
  let r := 1 + ‖x‖
  have hr : 0 < r := by dsimp [r]; positivity
  let t : (Fin d → ℤ) → ℝ := fun u => 1 + ‖u‖
  let D := (r / 2) ^ p
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let fin := @innerRadial d (3 * r) p
  let tail := @outerRadial d (2 * r) (2 * p)
  have hFin := hInner (r := 3 * r) (by positivity)
  have hTail := hOuter (r := 2 * r) (by positivity)
  have hshift : Summable (fun u => fin (u - x)) :=
    ((Equiv.addRight (-x)).summable_iff.mpr hFin.1).congr
      (fun _ => by rw [sub_eq_add_neg]; rfl)
  have hsumShift : (∑' u, fin (u - x)) = ∑' u, fin u := by
    simpa [sub_eq_add_neg] using (Equiv.addRight (-x)).tsum_eq fin
  have hpoint (u : Fin d → ℤ) :
      latticeKernel u * latticeKernel (u - x) ≤
        D * (fin u + fin (u - x)) + K * tail u := by
    have htri : r ≤ t u + t (u - x) := by
      have h := norm_sub_le u (u - x)
      rw [sub_sub_cancel] at h
      dsimp [t, r]
      linarith
    have hnear : t (u - x) ≤ t u + r := by
      dsimp [t, r]
      linarith [norm_sub_le u x]
    have hfar : t u ≤ t (u - x) + r := by
      have h := norm_add_le (u - x) x
      rw [sub_add_cancel] at h
      dsimp [t, r]
      linarith
    have hpNonneg (v : Fin d → ℤ) : 0 ≤ t v ^ p := by dsimp [t]; positivity
    have hFinNonneg (v : Fin d → ℤ) : 0 ≤ fin v := by
      dsimp [fin, innerRadial]
      split_ifs <;> positivity
    have hTailNonneg : 0 ≤ tail u := by
      dsimp [tail, outerRadial]
      split_ifs <;> positivity
    change t u ^ p * t (u - x) ^ p ≤ _
    have htailNonneg : 0 ≤ K * tail u := mul_nonneg hK hTailNonneg
    by_cases hu : t u ≤ 2 * r
    · have hu' : t u ≤ 3 * r := by linarith
      have hv' : t (u - x) ≤ 3 * r := by linarith
      by_cases hlarge : r / 2 ≤ t u
      · have hbound : t u ^ p ≤ D :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlarge hp
        have hval : fin (u - x) = t (u - x) ^ p := by
          dsimp [fin, innerRadial]
          rw [if_pos hv']
        calc
          _ ≤ D * t (u - x) ^ p := mul_le_mul_of_nonneg_right hbound (hpNonneg _)
          _ ≤ D * (fin u + fin (u - x)) := by
            rw [← hval]
            exact mul_le_mul_of_nonneg_left (by linarith [hFinNonneg u]) hD
          _ ≤ _ := le_add_of_nonneg_right htailNonneg
      · have hlarge' : r / 2 ≤ t (u - x) := by
          have hsmall : t u < r / 2 := lt_of_not_ge hlarge
          dsimp only [t, r] at htri hsmall ⊢
          linarith only [htri, hsmall]
        have hbound : t (u - x) ^ p ≤ D :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlarge' hp
        have hval : fin u = t u ^ p := by
          dsimp [fin, innerRadial]
          rw [if_pos hu']
        calc
          _ ≤ t u ^ p * D := mul_le_mul_of_nonneg_left hbound (hpNonneg _)
          _ ≤ D * (fin u + fin (u - x)) := by
            rw [mul_comm, ← hval]
            exact mul_le_mul_of_nonneg_left (by linarith [hFinNonneg (u - x)]) hD
          _ ≤ _ := le_add_of_nonneg_right htailNonneg
    · have hlarge' : t u / 2 ≤ t (u - x) := by
        have hlarge : 2 * r < t u := lt_of_not_ge hu
        dsimp only [t, r] at hfar hlarge ⊢
        linarith only [hfar, hlarge]
      have hbound : t (u - x) ^ p ≤ (t u / 2) ^ p :=
        Real.rpow_le_rpow_of_nonpos (by dsimp [t]; positivity) hlarge' hp
      have hval : tail u = t u ^ (2 * p) := by
        dsimp [tail, outerRadial]
        rw [if_pos (le_of_lt (lt_of_not_ge hu))]
      calc
        _ ≤ t u ^ p * (t u / 2) ^ p := mul_le_mul_of_nonneg_left hbound (hpNonneg _)
        _ = K * tail u := by
          rw [rpow_div_two (by dsimp [t]; positivity), mul_left_comm, ← Real.rpow_add (by
            dsimp [t]
            positivity), hval]
          congr 2
          ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hD (add_nonneg (hFinNonneg _) (hFinNonneg _)))
  have hsum := (greenConvolution_summable latticeKernel_nonneg
    (latticeKernel_square_summable hd) x).tsum_le_tsum hpoint
      (((hFin.1.add hshift).mul_left D).add (hTail.1.mul_left K))
  unfold greenConvolution
  refine hsum.trans ?_
  rw [Summable.tsum_add ((hFin.1.add hshift).mul_left D) (hTail.1.mul_left K),
    (hFin.1.add hshift).tsum_mul_left, hTail.1.tsum_mul_left,
    hFin.1.tsum_add hshift, hsumShift]
  calc
    _ ≤ D * ((A * (3 * r) ^ ((d : ℝ) + p)) + (A * (3 * r) ^ ((d : ℝ) + p))) +
        K * (B * (2 * r) ^ ((d : ℝ) + 2 * p)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hFin.2 hFin.2) hD)
        (mul_le_mul_of_nonneg_left hTail.2 hK)
    _ = C * r ^ (4 - (d : ℝ)) := by
      rw [show 4 - (d : ℝ) = (d : ℝ) + 2 * p by dsimp [p]; ring]
      dsimp [D, C]
      rw [rpow_div_two hr.le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
        show (2 : ℝ) ^ (-p) = K by rfl]
      have hpow : r ^ p * r ^ ((d : ℝ) + p) = r ^ ((d : ℝ) + 2 * p) := by
        rw [← Real.rpow_add hr]
        congr 1
        ring
      linear_combination 2 * K * A * (3 : ℝ) ^ ((d : ℝ) + p) * hpow

end ArborealGas
