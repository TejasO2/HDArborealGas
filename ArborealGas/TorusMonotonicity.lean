import ArborealGas.GhostFieldSqueeze

/-! # Monotonicity of the periodic singleton probability

The pressure derivative is expressed in terms of the marked torus. To apply
the comparison for general weighted ghost forests, first identify their test
probabilities at a constant positive field. -/

namespace ArborealGas

open scoped BigOperators

/-- Both descriptions give the same probability of marking every test site.
Cancel the strictly positive product of test fields. -/
theorem torusSitePatternProbability_eq_ghostPatternProbability
    (scale : TorusScale) (d n : ℕ) {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    (S : Finset (TorusSite scale d n)) :
    torusSitePatternProbability scale d n β h S =
      ghostPatternProbability (torusGraph scale d n) (fun _ => β) (fun _ => h) S := by
  classical
  apply mul_left_cancel₀ (pow_ne_zero S.card hh.ne')
  rw [← torusAllMarks_probability scale d n β h hh S]
  unfold torusProbability torusPartition ghostPatternProbability
  rw [← mul_div_assoc, ghostPatternWeight_empty, Finset.sum_filter]
  have hm := ghostPatternWeight_mul_test_field (torusGraph scale d n)
    (fun _ => β) (fun _ => h) S
  rw [Finset.prod_const] at hm
  rw [hm]
  simp only [torusForestWeight_eq_weightedGhostForest scale d n β h hβ hh.le]

/-- At any volume, increasing the constant positive field decreases the
probability that the component of the origin carries no mark. -/
theorem periodicPattern_singleton_antitone
    (star : WeightedForestStarStability) (negative : StrongRayleighNegativeAssociation)
    (scale : TorusScale) (d n : ℕ) {β h s : ℝ} (hβ : 0 < β) (hh : 0 < h) (hs : h < s) :
    periodicPattern scale d β s n {0} ≤ periodicPattern scale d β h n {0} := by
  classical
  have hinj : Set.InjOn (torusSite scale n) (↑({0} : Finset (Lattice d)) : Set (Lattice d)) := by
    rw [Finset.coe_singleton]
    exact Set.injOn_singleton _ _
  rw [periodicPattern_eq_torusSitePatternProbability scale d n β s {0} hinj,
    periodicPattern_eq_torusSitePatternProbability scale d n β h {0} hinj,
    torusSitePatternProbability_eq_ghostPatternProbability scale d n hβ.le (hh.trans hs),
    torusSitePatternProbability_eq_ghostPatternProbability scale d n hβ.le hh]
  have hc := ghostPattern_compact_comparison_default star negative (torusGraph scale d n)
    (fun _ => β) (fun _ => hβ.le) (fun _ _ => hβ) (fun _ => h) (fun _ => s - h)
    (fun _ => hh.le) (fun _ => sub_pos.mpr hs)
    (({0} : Finset (Lattice d)).image (torusSite scale n))
  dsimp only at hc
  simpa only [show h + (s - h) = s by ring] using sub_nonneg.mp hc.1

end ArborealGas
