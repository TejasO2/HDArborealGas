import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Square summability of the lattice Green-function envelope

On the integer lattice of dimension d, the norm on the finite product is the
supremum norm. Each coordinate factor with exponent -2(d-2)/d majorizes the
corresponding power of the supremum norm. Since 2(d-2)/d > 1 for d ≥ 5,
the majorizing product is summable.
-/

open Filter
open scoped BigOperators

namespace ArborealGas

/-- The Green-function envelope \((1+\lVert x\rVert_\infty)^{2-d}\). -/
noncomputable def latticeKernel {d : ℕ} (x : Fin d → ℤ) : ℝ :=
  (1 + ‖x‖) ^ (2 - (d : ℝ))

theorem latticeKernel_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ latticeKernel x := by
  unfold latticeKernel
  positivity

private theorem summable_coordinate {p : ℝ} (hp : 1 < p) :
    Summable (fun z : ℤ => (1 + ‖z‖) ^ (-p)) := by
  have h := Real.summable_abs_int_rpow hp
  have hmajor : Summable (fun z : ℤ => if z = 0 then (1 : ℝ) else |(z : ℝ)| ^ (-p)) :=
    h.congr_cofinite <| (eventually_cofinite_ne (0 : ℤ)).mono (fun z hz => by simp [hz])
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_) hmajor
  by_cases hz : z = 0
  · simp [hz]
  simp only [if_neg hz, Int.norm_eq_abs]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.2 (Int.cast_ne_zero.2 hz)) (by linarith)
    (by linarith)

private theorem summable_coordinate_product (f : ℤ → ℝ) (hf : 0 ≤ f) (hs : Summable f)
    (d : ℕ) : Summable (fun x : Fin d → ℤ => ∏ i, f (x i)) := by
  induction d with
  | zero =>
    letI : Subsingleton (Fin 0 → ℤ) := ⟨fun x y => funext (fun i => Fin.elim0 i)⟩
    letI : Fintype (Fin 0 → ℤ) := Fintype.ofSubsingleton (fun _ => 0)
    exact (hasSum_fintype _).summable
  | succ d ih =>
    let tailProduct (x : Fin d → ℤ) := ∏ i, f (x i)
    have htail : 0 ≤ tailProduct := fun x => Finset.prod_nonneg (fun i _ => hf (x i))
    have hprod : Summable (fun x : ℤ × (Fin d → ℤ) => f x.1 * tailProduct x.2) :=
      hs.mul_of_nonneg (g := tailProduct) ih hf htail
    have hchange := (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).symm.summable_iff.2 hprod
    simpa only [Function.comp_def, Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.tail,
      tailProduct] using hchange

theorem latticeKernel_square_summable {d : ℕ} (hd : 5 ≤ d) :
    Summable (fun x : Fin d → ℤ => latticeKernel x ^ 2) := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by linarith
  let p : ℝ := 2 * ((d : ℝ) - 2) / d
  have hp : 1 < p := (lt_div_iff₀ hdp).2 (by linarith)
  let coordinate (z : ℤ) : ℝ := (1 + ‖z‖) ^ (-p)
  have hsum : Summable (fun x : Fin d → ℤ => ∏ i, coordinate (x i)) :=
    summable_coordinate_product coordinate (fun _ => by dsimp [coordinate]; positivity)
      (summable_coordinate hp) d
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_) hsum
  have hexp : (2 - (d : ℝ)) * 2 = (-p) * d := by
    dsimp [p]
    field_simp [hdp.ne']
    ring
  calc
    latticeKernel x ^ 2 = ((1 + ‖x‖) ^ (-p)) ^ d := by
      rw [latticeKernel, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ d,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num only [Nat.cast_ofNat]
      rw [hexp]
    _ = ∏ _i : Fin d, (1 + ‖x‖) ^ (-p) := by simp
    _ ≤ ∏ i, coordinate (x i) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add_left (norm_le_pi_norm x i) 1) (by linarith)

/-- A shift by an edge of length at most one changes the envelope by at most
\(2^{d-2}\). -/
theorem latticeKernel_shift {d : ℕ} (hd : 2 ≤ d) (v step : Fin d → ℤ) (hstep : ‖step‖ ≤ 1) :
    latticeKernel (v + step) ≤ (2 : ℝ) ^ ((d : ℝ) - 2) * latticeKernel v := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hnorm : ‖v‖ ≤ ‖v + step‖ + ‖step‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (v + step) step
  have hbase : (1 + ‖v‖) / 2 ≤ 1 + ‖v + step‖ := by
    linarith [norm_nonneg (v + step)]
  unfold latticeKernel
  calc
    (1 + ‖v + step‖) ^ (2 - (d : ℝ)) ≤ ((1 + ‖v‖) / 2) ^ (2 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
    _ = (2 : ℝ) ^ ((d : ℝ) - 2) * (1 + ‖v‖) ^ (2 - (d : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv, mul_comm,
        ← Real.rpow_neg (by positivity), neg_sub]

/-- The lattice kernel product in the far region of estimate (7).
The edge endpoints are within distance one in the supremum norm. -/
theorem latticeKernel_product_far {d : ℕ} (hd : 2 ≤ d)
    (u v x : Fin d → ℤ) (hstep : ‖v - u‖ ≤ 1) (hfar : 2 * ‖x‖ < ‖u‖) :
    latticeKernel u * latticeKernel (v - x) ≤
      (3 : ℝ) ^ ((d : ℝ) - 2) * (1 + ‖u‖) ^ (4 - 2 * (d : ℝ)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have htri : ‖u‖ ≤ ‖v - x‖ + ‖x‖ + 1 := calc
    ‖u‖ = ‖v - (v - u)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖v‖ + ‖v - u‖ := norm_sub_le _ _
    _ ≤ ‖v - x‖ + ‖x‖ + 1 := by
      have hv : ‖v‖ ≤ ‖v - x‖ + ‖x‖ := by
        simpa using (norm_add_le (v - x) x)
      linarith
  have hbig : (1 + ‖u‖) / 3 ≤ 1 + ‖v - x‖ := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    linarith [norm_nonneg (v - x)]
  have hkernel : latticeKernel (v - x) ≤ (3 : ℝ) ^ ((d : ℝ) - 2) * latticeKernel u := calc
    _ ≤ ((1 + ‖u‖) / 3) ^ (2 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbig (by linarith)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv, mul_comm,
        ← Real.rpow_neg (by positivity), neg_sub, latticeKernel]
  calc
    _ ≤ latticeKernel u * ((3 : ℝ) ^ ((d : ℝ) - 2) * latticeKernel u) :=
      mul_le_mul_of_nonneg_left hkernel (latticeKernel_nonneg u)
    _ = _ := by
      rw [mul_left_comm, latticeKernel, ← Real.rpow_add (by positivity)]
      congr 2
      ring

/-- A signed coordinate step. -/
def directedStep {d : ℕ} (p : Fin d × Bool) : Fin d → ℤ :=
  fun i => if i = p.1 then (if p.2 then 1 else -1) else 0

theorem directedStep_norm_le_one {d : ℕ} (p : Fin d × Bool) :
    ‖directedStep p‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  by_cases hi : i = p.1
  · cases hsign : p.2 <;> simp [directedStep, hi, hsign]
  · simp [directedStep, hi]

theorem directedStep_injective {d : ℕ} :
    Function.Injective (@directedStep d) := by
  intro p q heq
  have hcoord : p.1 = q.1 := by
    by_contra hne
    have h := congrFun heq p.1
    cases hsign : p.2 <;> simp [directedStep, hsign, hne] at h
  have hsign : p.2 = q.2 := by
    have h := congrFun heq p.1
    cases hp : p.2 <;> cases hq : q.2 <;> simp [directedStep, hcoord, hp, hq] at h ⊢
  exact Prod.ext hcoord hsign

/-- Coordinate adjacency implies the norm condition in the kernel bounds. -/
theorem norm_sub_le_one_of_coordinate_neighbour {d : ℕ} (u v : Fin d → ℤ)
    (h : ∃ i : Fin d, (u i - v i).natAbs = 1 ∧ ∀ j, j ≠ i → u j = v j) :
    ‖v - u‖ ≤ 1 := by
  obtain ⟨i, hi, heq⟩ := h
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro j
  change ‖v j - u j‖ ≤ 1
  by_cases hj : j = i
  · subst j
    have hnorm : ‖u i - v i‖ = 1 := by
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natAbs, hi, Nat.cast_one]
    rw [norm_sub_rev, hnorm]
  · simp [heq j hj]

/-- The \(2d\) signed coordinate directions enumerate the lattice neighbours. -/
theorem coordinate_neighbour_iff_directedStep {d : ℕ} (u v : Fin d → ℤ) :
    (∃ i : Fin d, (u i - v i).natAbs = 1 ∧ ∀ j, j ≠ i → u j = v j) ↔
      ∃ p : Fin d × Bool, v = u + directedStep p := by
  constructor
  · rintro ⟨i, hi, heq⟩
    have hsign : v i - u i = 1 ∨ v i - u i = -1 := by omega
    have hvec (s : Bool) (h : v i - u i = if s then 1 else -1) :
        v = u + directedStep (i, s) := by
      funext j
      change v j = u j + directedStep (i, s) j
      by_cases hj : j = i
      · subst j
        simpa [directedStep, add_comm] using sub_eq_iff_eq_add.mp h
      · simp [directedStep, hj, heq j hj]
    rcases hsign with positive | negative
    · exact ⟨(i, true), hvec true positive⟩
    · exact ⟨(i, false), hvec false negative⟩
  · rintro ⟨⟨i, s⟩, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · change (u i - (u i + directedStep (i, s) i)).natAbs = 1
      simp [directedStep]
      cases s <;> omega
    · intro j hj
      change u j = u j + directedStep (i, s) j
      simp [directedStep, hj]

end ArborealGas
