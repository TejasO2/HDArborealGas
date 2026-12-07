import ArborealGas.DiffuseField
import ArborealGas.GibbsIntegration

/-! Apply the wired Gibbs rule to both parts of the normalized diffuse tilt. -/

namespace ArborealGas

open MeasureTheory
open scoped BigOperators

/-- The contribution of a configuration to the diffuse-field numerator. -/
noncomputable def diffusePatternWeight {d : ℕ} (m r : ℕ) (S : Finset (Lattice d)) :
    Configuration d → ℝ :=
  let V := diffuseCube d r
  (distinctAugmented S).indicator (fun ω => diffuseWeight m r ω *
    ∏ i ∈ S, (1 + (m : ℝ) * (((augmentedSection V ω i).card : ℝ) / V.card))⁻¹)

private theorem measurable_diffuseSectionSize {d : ℕ} (V : Finset (Lattice d)) (a : Lattice d) :
    Measurable (fun ω : Configuration d => ((augmentedSection V ω a).card : ℝ)) := by
  classical
  have hcard : (fun ω : Configuration d => ((augmentedSection V ω a).card : ℝ)) =
      fun ω => ∑ b ∈ V, if b ∈ wiredAugmentedClass ω a then 1 else 0 := by
    funext ω
    simp only [augmentedSection, Finset.sum_boole]
  rw [hcard]
  exact Finset.measurable_sum _ (fun b _ =>
    Measurable.ite (measurable_wiredClass_mem a b) measurable_const measurable_const)

theorem measurable_diffusePatternWeight {d : ℕ} (m r : ℕ) (S : Finset (Lattice d)) :
    Measurable (diffusePatternWeight m r S) := by
  unfold diffusePatternWeight
  refine ((measurable_diffuseWeight m r).mul ?_).indicator (measurableSet_distinctAugmented S)
  apply Finset.measurable_prod
  intro i _
  exact (measurable_const.add
    (measurable_const.mul ((measurable_diffuseSectionSize _ i).div_const _))).inv

theorem diffusePatternWeight_nonneg {d : ℕ} (m r : ℕ) (S : Finset (Lattice d))
    (ω : Configuration d) : 0 ≤ diffusePatternWeight m r S ω := by
  classical
  rw [diffusePatternWeight, Set.indicator_apply]
  split_ifs
  · apply mul_nonneg (zero_le_one.trans (diffuseWeight_nonneg m r ω))
    exact Finset.prod_nonneg (fun _ _ => by positivity)
  · rfl

/-- The diffuse local probability is exactly the ratio of its resampled
numerator and its resampled total mass for each finite Gibbs region. -/
theorem IsWiredGibbs.diffuseLocalProbability_resampling {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hG : IsWiredGibbs β μ)
    {E : Finset (Sym2 (Lattice d))} (hE : ∀ e ∈ E, IsLatticeEdge e)
    (m r : ℕ) (S : Finset (Lattice d)) :
    diffuseLocalProbability μ m r S =
    (∫ ω, ∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal *
      diffusePatternWeight m r S (replaceInterior E B ω) ∂μ) /
    (∫ ω, ∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal *
      diffuseWeight m r (replaceInterior E B ω) ∂μ) := by
  change (∫ ω, diffusePatternWeight m r S ω ∂μ) / (∫ ω, diffuseWeight m r ω ∂μ) = _
  rw [hG.integral_reconstructed_eq hE (measurable_diffusePatternWeight m r S)
      (diffusePatternWeight_nonneg m r S),
    hG.integral_reconstructed_eq hE (measurable_diffuseWeight m r)
      (fun ω => zero_le_one.trans (diffuseWeight_nonneg m r ω))]

end ArborealGas
