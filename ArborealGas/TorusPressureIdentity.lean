import ArborealGas.MarkedTorus
import ArborealGas.Pressure

/-!
# Derivative of the marked torus pressure

Differentiating the partition polynomial sums over the occupied ghost
edges. Deletion of the distinguished edge turns that sum into an
unmarked connection event.
-/

namespace ArborealGas

open MeasureTheory Filter Set
open scoped Topology BigOperators

private theorem hasDerivAt_torusForestWeight {scale : TorusScale} {d n : ℕ}
    (β : ℝ) {h : ℝ} (hh : 0 < h) (G : SimpleGraph (Option (TorusSite scale d n))) :
    HasDerivAt (fun s => torusForestWeight scale d n β s G)
      ((ghostMarks G).card * torusForestWeight scale d n β h G / h) h := by
  classical
  by_cases hG : G ≤ markedTorusGraph scale d n ∧ G.IsAcyclic
  · let k := (ghostMarks G).card
    let c := (max 0 β) ^ (torusBulk G).edgeSet.ncard
    have heq : (fun s => torusForestWeight scale d n β s G) =ᶠ[𝓝 h] (fun s => c * s ^ k) := by
      filter_upwards [Ioi_mem_nhds hh] with s hs
      have hs' : 0 < s := hs
      simp [torusForestWeight, hG, c, k, ghostMarks, max_eq_right hs'.le]
    have hd := ((hasDerivAt_id h).pow k).const_mul c
    apply (hd.congr_of_eventuallyEq heq).congr_deriv
    have heqh := heq.eq_of_nhds
    rw [heqh]
    simp only [id_eq, one_mul, mul_one]
    change c * ((k : ℝ) * h ^ (k - 1)) = (k : ℝ) * (c * h ^ k) / h
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one, pow_succ h k]; field_simp [hh.ne']; ring
  · simpa only [torusForestWeight, if_neg hG, mul_zero, zero_div] using
      hasDerivAt_const h (0 : ℝ)

private theorem hasDerivAt_torusPartition {scale : TorusScale} {d n : ℕ}
    (β : ℝ) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (torusPartition scale d n β)
      (∑ G : SimpleGraph (Option (TorusSite scale d n)),
        (ghostMarks G).card * torusForestWeight scale d n β h G / h) h := by
  classical
  unfold torusPartition
  exact HasDerivAt.sum (fun G _ => hasDerivAt_torusForestWeight β hh G)

private theorem torusSitePattern_singleton_origin {scale : TorusScale} {d n : ℕ}
    (β h : ℝ) (a : TorusSite scale d n) :
    torusSitePatternProbability scale d n β h {a} = periodicPattern scale d β h n {0} := by
  let b : Lattice d := fun i => (a i).val
  have hb : torusSite scale n b = a := by
    ext i
    simp only [torusSite, b, Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  have hsingleton : Set.InjOn (torusSite scale n) (↑({b} : Finset (Lattice d)) : Set (Lattice d)) := by
    rw [Finset.coe_singleton]
    exact Set.injOn_singleton _ _
  have heq := periodicPattern_eq_torusSitePatternProbability scale d n β h {b} hsingleton
  rw [Finset.image_singleton, hb, periodicPattern_singleton] at heq
  exact heq.symm

private theorem markedTorus_log_derivative {scale : TorusScale} {d n : ℕ}
    (β : ℝ) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun s => Real.log (torusPartition scale d n β s) /
      (Fintype.card (TorusSite scale d n) : ℝ))
      (periodicPattern scale d β h n {0}) h := by
  classical
  let Z := torusPartition scale d n β h
  have hZ : 0 < Z := torusPartition_pos _ _ _ _ _
  have hn : 0 < (Fintype.card (TorusSite scale d n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hd := ((hasDerivAt_torusPartition (scale := scale) (d := d) (n := n) β hh).log hZ.ne').div_const
    (Fintype.card (TorusSite scale d n) : ℝ)
  apply hd.congr_deriv
  have hw (G : SimpleGraph (Option (TorusSite scale d n))) :
      (ghostMarks G).card * torusForestWeight scale d n β h G / h =
        ∑ a : TorusSite scale d n, if a ∈ ghostMarks G then
          torusForestWeight scale d n β h G / h else 0 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  change ((∑ G : SimpleGraph (Option (TorusSite scale d n)),
    (ghostMarks G).card * torusForestWeight scale d n β h G / h) / Z) /
    (Fintype.card (TorusSite scale d n) : ℝ) = _
  simp_rw [hw]
  rw [Finset.sum_comm, Finset.sum_div]
  have haf (a : TorusSite scale d n) :
      (∑ G : SimpleGraph (Option (TorusSite scale d n)),
        if a ∈ ghostMarks G then torusForestWeight scale d n β h G / h else 0) / Z =
        periodicPattern scale d β h n {0} := by
    rw [← Finset.sum_filter, ← Finset.sum_div, div_right_comm]
    have hp := torusAllMarks_probability scale d n β h hh {a}
    simp only [Finset.singleton_subset_iff, Finset.card_singleton, pow_one] at hp
    change (∑ G ∈ Finset.univ.filter (fun G => a ∈ ghostMarks G),
      torusForestWeight scale d n β h G) / Z / h = _
    have heq : (∑ G ∈ Finset.univ.filter (fun G => a ∈ ghostMarks G),
      torusForestWeight scale d n β h G) / Z =
      torusProbability scale d n β h (fun G => a ∈ ghostMarks G) := by
      unfold torusProbability
      congr 1
      exact Finset.sum_congr (by ext G; simp) (fun _ _ => rfl)
    rw [heq, hp]
    rw [torusSitePattern_singleton_origin β h a]
    exact mul_div_cancel_left₀ _ hh.ne'
  simp_rw [haf]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn.ne'

private theorem continuous_torusPartition (scale : TorusScale) (d n : ℕ) (β : ℝ) :
    Continuous (torusPartition scale d n β) := by
  classical
  unfold torusPartition
  apply continuous_finset_sum _
  intro G _
  let k := (ghostMarks G).card
  change Continuous (fun h => torusForestWeight scale d n β h G)
  by_cases hG : G ≤ markedTorusGraph scale d n ∧ G.IsAcyclic
  · simp only [torusForestWeight, if_pos hG]
    exact continuous_const.mul ((continuous_const.max continuous_id).pow _)
  · simp only [torusForestWeight, if_neg hG]
    exact continuous_const

/-- The normalized torus log-partition increment equals the rescaled
integral of the one-site unmarked probability. -/
theorem periodicPressure_eq_log_torusPartition (scale : TorusScale) (d n : ℕ)
    (β : ℝ) {h : ℝ} (hh : 0 < h) :
    periodicPressure (fun s => periodicPattern scale d β s n {0}) h =
      (Real.log (torusPartition scale d n β h) -
        Real.log (torusPartition scale d n β 0)) /
        ((Fintype.card (TorusSite scale d n) : ℝ) * h) := by
  let f (s : ℝ) := Real.log (torusPartition scale d n β s) /
    (Fintype.card (TorusSite scale d n) : ℝ)
  have hcont : Continuous f :=
    ((continuous_torusPartition scale d n β).log
      (fun x => (torusPartition_pos scale d n β x).ne')).div_const _
  have hq : Continuous (fun s => periodicPattern scale d β s n {0}) := by
    exact continuous_torusProbability scale d n β _
  have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le
    hcont.continuousOn (fun s hs => markedTorus_log_derivative β hs.1) (hq.intervalIntegrable _ _)
  unfold periodicPressure
  rw [← intervalIntegral.integral_of_le (b := (1 : ℝ)) zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun s => periodicPattern scale d β s n {0}) hh.ne',
    mul_zero, mul_one, hintegral]
  unfold f
  simp only [smul_eq_mul]
  ring

end ArborealGas
