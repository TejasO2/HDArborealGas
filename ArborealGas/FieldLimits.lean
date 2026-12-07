import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Instances.Real.Lemmas

/-! A positive-field pointwise limit has a Borel extension. -/

namespace ArborealGas

open Filter
open scoped Topology

/-- Extend a limit specified on positive fields by zero on the complement,
and express it as a pointwise limit of Borel functions. -/
theorem measurable_positive_field_limit (f : ℕ → ℝ → ℝ) (q : ℝ → ℝ)
    (hf : ∀ n, Measurable (f n))
    (hlim : ∀ h > 0, ∀ ε > 0, ∃ N, ∀ n ≥ N, |f n h - q h| < ε) :
    Measurable (fun h => if 0 < h then q h else 0) := by
  apply measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) h => if 0 < h then f n h else 0)
  · intro n
    exact Measurable.ite measurableSet_Ioi (hf n) measurable_const
  · apply tendsto_pi_nhds.mpr
    intro h
    by_cases hh : 0 < h
    · simpa [hh] using
        (Metric.tendsto_atTop.mpr (by simpa only [Real.dist_eq] using hlim h hh) :
          Tendsto (fun n => f n h) atTop (𝓝 (q h)))
    · simp [hh, tendsto_const_nhds]

end ArborealGas
