import ArborealGas.Measurability
import ArborealGas.Pressure

/-! The abstract pressure comparison applied to the size of the actual root tree. -/

namespace ArborealGas

open Filter MeasureTheory Set
open scoped Topology

private theorem measurableSet_tree_eq {d : ℕ} (a : Lattice d) (A : Set (Lattice d)) :
    MeasurableSet {ω : Configuration d | tree ω a = A} := by
  classical
  have heq : {ω : Configuration d | tree ω a = A} =
      ⋂ b : Lattice d, {ω | b ∈ tree ω a ↔ b ∈ A} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter]
    exact Set.ext_iff
  rw [heq]
  apply MeasurableSet.iInter
  intro b
  by_cases hb : b ∈ A
  · simpa only [hb, iff_true] using measurableSet_tree_mem a b
  · simpa only [hb, iff_false, ← Set.compl_setOf] using (measurableSet_tree_mem a b).compl

theorem measurable_tree_ncard {d : ℕ} (a : Lattice d) :
    Measurable (fun ω : Configuration d => (tree ω a).ncard) := by
  classical
  apply measurable_to_countable'
  intro n
  change MeasurableSet {ω : Configuration d | (tree ω a).ncard = n}
  by_cases hn : n = 0
  · subst n
    have heq : {ω : Configuration d | (tree ω a).ncard = 0} = percolatesAt a := by
      ext ω
      constructor
      · intro h
        by_contra hfin
        have ht : (tree ω a).Finite := by
          simpa [percolatesAt, Set.Infinite] using hfin
        have ha : a ∈ tree ω a :=
          SimpleGraph.ConnectedComponent.eq.mpr SimpleGraph.Reachable.rfl
        have hpos := (Set.ncard_pos ht).mpr ⟨a, ha⟩
        exact hpos.ne' h
      · exact fun h => Set.Infinite.ncard h
    rw [heq]
    exact measurableSet_percolatesAt a
  · have heq : {ω : Configuration d | (tree ω a).ncard = n} =
        ⋃ F : Finset (Lattice d), {ω | tree ω a = (F : Set (Lattice d)) ∧ F.card = n} := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · intro h
        have ht : (tree ω a).Finite := Set.finite_of_ncard_pos (by
          rw [h]
          exact Nat.pos_of_ne_zero hn)
        exact ⟨ht.toFinset, ht.coe_toFinset.symm, (Set.ncard_eq_toFinset_card _ ht).symm.trans h⟩
      · rintro ⟨F, hF, hcard⟩
        rw [hF, Set.ncard_coe_Finset, hcard]
    rw [heq]
    apply MeasurableSet.iUnion
    intro F
    by_cases hF : F.card = n
    · simpa only [hF, and_true] using measurableSet_tree_eq a (F : Set (Lattice d))
    · simp [hF]

/-- The normalized pressure contribution written directly using the origin
tree of a configuration. -/
noncomputable def rootTreePressure {d : ℕ} (μ : Measure (Configuration d)) (h : ℝ) : ℝ :=
  finiteTreePressure μ (separatedFinite {0})
    (fun ω => ((tree ω 0).ncard : ℝ)) h

/-- The pressure inequality for the actual probability of a finite origin tree. -/
theorem rootDensity_le_periodic {d : ℕ} (μ : Measure (Configuration d))
    [IsFiniteMeasure μ] (p : ℕ → ℝ → ℝ) (qField : ℝ → ℝ) (q : ℝ)
    (hMeas : ∀ n, Measurable (p n)) (hFieldMeas : Measurable qField)
    (hBound : ∀ n s, 0 < s → 0 ≤ p n s ∧ p n s ≤ 1)
    (hVolume : ∀ s > 0, Tendsto (fun n => p n s) atTop (𝓝 (qField s)))
    (hField : Tendsto qField (𝓝[Set.Ioi 0] 0) (𝓝 q))
    (err : ℝ → ℕ → ℝ) (hErr : ∀ h > 0, Tendsto (err h) atTop (𝓝 0))
    (hJensen : ∀ h > 0, ∀ n, rootTreePressure μ h ≤ periodicPressure (p n) h + err h n) :
    δ μ {0} ≤ q := by
  unfold δ
  refine finiteRootProbability_le_periodic μ (separatedFinite {0}) ?_
    (fun ω => ((tree ω 0).ncard : ℝ)) ?_ ?_ p qField q hMeas hFieldMeas hBound hVolume
    hField err hErr hJensen
  · rw [separatedFinite_singleton]
    exact (measurableSet_percolatesAt (0 : Lattice d)).compl
  · exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_tree_ncard 0)
  · intro ω hω
    have hfin : (tree ω (0 : Lattice d)).Finite := hω.1 0 (Finset.mem_singleton_self 0)
    have hmem : (0 : Lattice d) ∈ tree ω 0 :=
      SimpleGraph.ConnectedComponent.eq.mpr SimpleGraph.Reachable.rfl
    change (0 : ℝ) < ((tree ω 0).ncard : ℝ)
    exact_mod_cast (Set.ncard_pos hfin).mpr ⟨0, hmem⟩

/-- The form used with the epsilon–tail periodic estimates. -/
theorem rootDensity_le_periodic_of_eps {d : ℕ} (μ : Measure (Configuration d))
    [IsFiniteMeasure μ] (p : ℕ → ℝ → ℝ) (qField : ℝ → ℝ) (q : ℝ)
    (hMeas : ∀ n, Measurable (p n)) (hFieldMeas : Measurable qField)
    (hBound : ∀ n s, 0 < s → 0 ≤ p n s ∧ p n s ≤ 1)
    (hVolume : ∀ s > 0, ∀ ε > 0, ∃ N, ∀ n ≥ N, |p n s - qField s| < ε)
    (hField : ∀ ε > 0, ∃ η > 0, ∀ h, 0 < h → h < η → |qField h - q| < ε)
    (err : ℝ → ℕ → ℝ) (hErr : ∀ h > 0, Tendsto (err h) atTop (𝓝 0))
    (hJensen : ∀ h > 0, ∀ n, rootTreePressure μ h ≤ periodicPressure (p n) h + err h n) :
    δ μ {0} ≤ q := by
  refine rootDensity_le_periodic μ p qField q hMeas hFieldMeas hBound ?_ ?_ err hErr hJensen
  · intro s hs
    exact Metric.tendsto_atTop.mpr (by simpa only [Real.dist_eq] using hVolume s hs)
  · apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hε
    obtain ⟨η, hη, hfield⟩ := hField ε hε
    refine ⟨η, hη, fun x hx hdist => ?_⟩
    have hx' : 0 < x := hx
    have hsmall : x < η := by simpa [Real.dist_eq, abs_of_pos hx'] using hdist
    simpa only [Real.dist_eq] using hfield x hx' hsmall

end ArborealGas
