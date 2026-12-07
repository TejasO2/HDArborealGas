import ArborealGas.Measurability
import ArborealGas.LatticeKernel

/-!
# Occupied-graph events used in the two cuts

All distances and paths here use the occupied edges. The distance is used
only on the event that the two sites belong to the same finite component.
-/

namespace ArborealGas

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The two pairs connect in distinct finite occupied trees. -/
theorem measurableSet_twoFinite {d : ℕ} (a u v b : Lattice d) :
    MeasurableSet (twoFinite a u v b) := by
  unfold twoFinite
  refine ((measurableSet_sameFinite a u).inter (measurableSet_sameFinite v b)).inter ?_
  have hEq : {ω : Configuration d | tree ω a ≠ tree ω b} = {ω | ω.Reachable a b}ᶜ := by
    ext ω
    simp [tree_eq_iff_reachable]
  rw [hEq]
  exact (measurableSet_reachable a b).compl

/-- The ordered two-tree event is unchanged if the endpoints of the second
connection are interchanged. -/
theorem twoFinite_right_comm {d : ℕ} (a u v b : Lattice d) :
    twoFinite a u v b = twoFinite a u b v := by
  ext ω
  simp only [twoFinite, mem_inter_iff, sameFinite, mem_setOf_eq]
  constructor
  · rintro ⟨⟨h₁, h₂, hf⟩, hne⟩
    exact ⟨⟨h₁, h₂.symm, h₂ ▸ hf⟩, fun heq => hne (heq.trans h₂)⟩
  · rintro ⟨⟨h₁, h₂, hf⟩, hne⟩
    exact ⟨⟨h₁, h₂.symm, h₂ ▸ hf⟩, fun heq => hne (heq.trans h₂)⟩

private theorem measurableSet_walkLength {d : ℕ} (n : ℕ) (a b : Lattice d) :
    MeasurableSet {ω : Configuration d | ∃ w : ω.Walk a b, w.length = n} := by
  induction n generalizing a with
  | zero =>
      have hEq : {ω : Configuration d | ∃ w : ω.Walk a b, w.length = 0} =
          {ω | a = b} := by
        ext ω
        constructor
        · rintro ⟨w, hw⟩
          cases w with
          | nil => rfl
          | cons h q => simp at hw
        · intro h
          change a = b at h
          subst b
          exact ⟨.nil, rfl⟩
      rw [hEq]
      exact MeasurableSet.const _
  | succ n ih =>
      have hEq : {ω : Configuration d | ∃ w : ω.Walk a b, w.length = n + 1} =
          ⋃ c : Lattice d, {ω : Configuration d | ω.Adj a c} ∩
            {ω : Configuration d | ∃ w : ω.Walk c b, w.length = n} := by
        ext ω
        simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
        constructor
        · rintro ⟨w, hw⟩
          cases w with
          | nil => simp at hw
          | @cons _ c _ h q => exact ⟨c, h, q, Nat.succ.inj hw⟩
        · rintro ⟨c, h, q, hq⟩
          exact ⟨.cons h q, congrArg Nat.succ hq⟩
      rw [hEq]
      exact MeasurableSet.iUnion (fun c => (measurableSet_edge a c).inter (ih c))

/-- The distance between two sites in the occupied graph is measurable.
It equals zero on disconnected pairs by the Mathlib distance convention. -/
theorem measurable_occupiedDist {d : ℕ} (a b : Lattice d) :
    Measurable (fun ω : Configuration d => ω.dist a b) := by
  apply measurable_to_countable'
  intro n
  have hEq : {ω : Configuration d | ω.dist a b = n} =
      ({ω | ∃ w : ω.Walk a b, w.length = n} ∩
        ⋂ k : Fin n, {ω | ∃ w : ω.Walk a b, w.length = (k : ℕ)}ᶜ) ∪
        ({ω | ¬ ω.Reachable a b} ∩ {ω | n = 0}) := by
    ext ω
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · intro hd
      by_cases hr : ω.Reachable a b
      · left
        obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
        refine ⟨⟨w, hw.trans hd⟩, fun k ⟨q, hq⟩ => ?_⟩
        exact (not_le_of_gt k.isLt) (by simpa only [hd, hq] using ω.dist_le q)
      · right
        exact ⟨hr, hd.symm.trans (ω.dist_eq_zero_of_not_reachable hr)⟩
    · rintro (⟨⟨w, hw⟩, hnone⟩ | ⟨hr, hn⟩)
      · have hle : ω.dist a b ≤ n := (ω.dist_le w).trans_eq hw
        refine le_antisymm hle (le_of_not_gt (fun hlt => ?_))
        exact hnone ⟨ω.dist a b, hlt⟩ (show ω.Reachable a b from ⟨w⟩).exists_walk_length_eq_dist
      · exact (ω.dist_eq_zero_of_not_reachable hr).trans hn.symm
  change MeasurableSet {ω : Configuration d | ω.dist a b = n}
  rw [hEq]
  refine ((measurableSet_walkLength n a b).inter
    (MeasurableSet.iInter (fun k : Fin n => (measurableSet_walkLength (k : ℕ) a b).compl))).union ?_
  simpa only [compl_setOf] using
    (measurableSet_reachable a b).compl.inter (MeasurableSet.const (n = 0))

/-- Number of vertices of the unique occupied path on a common finite tree.
It is zero when the event fails. On a diagonal pair in a finite tree the
path consists of its single endpoint. -/
noncomputable def finitePathVertexCount {d : ℕ} (a b : Lattice d) :
    Configuration d → ℕ := by
  classical
  exact fun ω => if ω ∈ sameFinite a b then ω.dist a b + 1 else 0

theorem measurable_finitePathVertexCount {d : ℕ} (a b : Lattice d) :
    Measurable (finitePathVertexCount a b) := by
  unfold finitePathVertexCount
  exact ((measurable_occupiedDist a b).add_const 1).ite
    (measurableSet_sameFinite a b) measurable_const

/-- On the occupied forest this count is the length of the support of any
simple occupied path between the two sites, with endpoints included. -/
theorem finitePathVertexCount_eq_support_length {d : ℕ}
    {a b : Lattice d} {ω : Configuration d} (hω : ω.IsAcyclic)
    (hfin : ω ∈ sameFinite a b) (p : ω.Path a b) :
    finitePathVertexCount a b ω = p.1.support.length := by
  have hr : ω.Reachable a b := ⟨p.1⟩
  obtain ⟨q, hpath, hq⟩ := hr.exists_path_of_dist
  have heq : p.1 = q := congrArg Subtype.val (hω.path_unique p ⟨q, hpath⟩)
  simp only [finitePathVertexCount, if_pos hfin, SimpleGraph.Walk.length_support, heq, hq]

/-- Expected finite path vertex count, allowed to be infinite. -/
noncomputable def finitePathVertexMass {d : ℕ} (μ : Measure (Configuration d))
    (a b : Lattice d) : ℝ≥0∞ :=
  ∫⁻ ω, (finitePathVertexCount a b ω : ℝ≥0∞) ∂μ

/-- The real expectation of the finite path vertex count. In applications this
is used after establishing integrability (or finiteness of the lower integral). -/
noncomputable def finitePathVertexMean {d : ℕ} (μ : Measure (Configuration d))
    (a b : Lattice d) : ℝ :=
  ∫ ω, (finitePathVertexCount a b ω : ℝ) ∂μ


/-- The event that the finite occupied path from a to b passes through z.
The reachability conditions exclude the zero-distance convention for
disconnected sites. -/
def finitePathThrough {d : ℕ} (a b z : Lattice d) : Set (Configuration d) :=
  sameFinite a b ∩ {ω | ω.Reachable a z} ∩ {ω | ω.Reachable z b} ∩
    {ω : Configuration d | ω.dist a z + ω.dist z b = ω.dist a b}

theorem measurableSet_finitePathThrough {d : ℕ} (a b z : Lattice d) :
    MeasurableSet (finitePathThrough a b z) := by
  unfold finitePathThrough
  apply MeasurableSet.inter (((measurableSet_sameFinite a b).inter
    (measurableSet_reachable a z)).inter (measurableSet_reachable z b))
  exact measurableSet_eq_fun_of_countable ((measurable_occupiedDist a z).add (measurable_occupiedDist z b))
    (measurable_occupiedDist a b)

private theorem path_length_eq_dist {d : ℕ}
    {a b : Lattice d} {ω : Configuration d} (hω : ω.IsAcyclic) (p : ω.Path a b) :
    p.1.length = ω.dist a b := by
  have hr : ω.Reachable a b := ⟨p.1⟩
  obtain ⟨q, hpath, hq⟩ := hr.exists_path_of_dist
  have heq : p.1 = q := congrArg Subtype.val (hω.path_unique p ⟨q, hpath⟩)
  rwa [heq]

theorem finitePathThrough_iff_mem_support {d : ℕ}
    {a b z : Lattice d} {ω : Configuration d} (hω : ω.IsAcyclic)
    (hfin : ω ∈ sameFinite a b) (p : ω.Path a b) :
    ω ∈ finitePathThrough a b z ↔ z ∈ p.1.support := by
  classical
  constructor
  · rintro ⟨⟨⟨_, hleft⟩, hright⟩, hadd⟩
    obtain ⟨l, hl⟩ := (show ω.Reachable a z from hleft).exists_walk_length_eq_dist
    obtain ⟨r, hr⟩ := (show ω.Reachable z b from hright).exists_walk_length_eq_dist
    have hmin : (l.append r).length = ω.dist a b := by
      simpa only [SimpleGraph.Walk.length_append, hl, hr] using hadd
    have hlr : p.1 = l.append r := congrArg Subtype.val
      (hω.path_unique p ⟨l.append r, (l.append r).isPath_of_length_eq_dist hmin⟩)
    rw [hlr, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl l.end_mem_support
  · intro hz
    let l := p.1.takeUntil z hz
    let r := p.1.dropUntil z hz
    have hl := path_length_eq_dist hω ⟨l, p.2.takeUntil hz⟩
    have hr := path_length_eq_dist hω ⟨r, p.2.dropUntil hz⟩
    have hsum : l.length + r.length = p.1.length := by
      rw [← SimpleGraph.Walk.length_append, p.1.take_spec hz]
    have hmin := path_length_eq_dist hω p
    refine ⟨⟨⟨hfin, ⟨l⟩⟩, ⟨r⟩⟩, ?_⟩
    change ω.dist a z + ω.dist z b = ω.dist a b
    change l.length = ω.dist a z at hl
    change r.length = ω.dist z b at hr
    omega

/-- The total mass of the vertex-coincidence events equals the expectation of
the finite path vertex count. -/
theorem tsum_measure_finitePathThrough {d : ℕ} (μ : Measure (Configuration d))
    (hforest : ∀ᵐ ω ∂μ, ω.IsAcyclic) (a b : Lattice d) :
    (∑' z, μ (finitePathThrough a b z)) = finitePathVertexMass μ a b := by
  classical
  have hpoint (ω : Configuration d) (hω : ω.IsAcyclic) :
      (∑' z, (finitePathThrough a b z).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
        (finitePathVertexCount a b ω : ℝ≥0∞) := by
    by_cases hfin : ω ∈ sameFinite a b
    · have hr : ω.Reachable a b := (tree_eq_iff_reachable ω a b).mp hfin.1
      obtain ⟨w, hw, _⟩ := hr.exists_path_of_dist
      let p : ω.Path a b := ⟨w, hw⟩
      have hevent (z : Lattice d) : ω ∈ finitePathThrough a b z ↔ z ∈ w.support.toFinset :=
        (finitePathThrough_iff_mem_support hω hfin p).trans List.mem_toFinset.symm
      rw [tsum_eq_sum (s := w.support.toFinset) (fun z hz => indicator_of_not_mem
        ((hevent z).not.mpr hz) _)]
      have hval (z : Lattice d) (hz : z ∈ w.support.toFinset) :
          (finitePathThrough a b z).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
        indicator_of_mem ((hevent z).mpr hz) _
      rw [Finset.sum_congr rfl hval]
      simp [List.toFinset_card_of_nodup hw.support_nodup,
        finitePathVertexCount_eq_support_length hω hfin p, p]
    · have hval (z : Lattice d) :
          (finitePathThrough a b z).indicator (fun _ => (1 : ℝ≥0∞)) ω = 0 :=
        indicator_of_not_mem (fun h => hfin h.1.1.1) _
      simp [hval, finitePathVertexCount, hfin]
  unfold finitePathVertexMass
  calc
    (∑' z, μ (finitePathThrough a b z)) =
        ∑' z, ∫⁻ ω, (finitePathThrough a b z).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
      apply tsum_congr
      intro z
      exact (lintegral_indicator_one (measurableSet_finitePathThrough a b z)).symm
    _ = ∫⁻ ω, ∑' z, (finitePathThrough a b z).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ :=
      (lintegral_tsum (fun z =>
        (measurable_const.indicator (measurableSet_finitePathThrough a b z)).aemeasurable)).symm
    _ = _ := lintegral_congr_ae (hforest.mono hpoint)

/-- Expected number of ordered incidences between a vertex of the finite
path and a lattice neighbour in an infinite occupied tree. This sum counts
each site–neighbour incidence once, including separate neighbours belonging
to the same infinite tree. -/
noncomputable def finitePathBoundaryMass {d : ℕ} (μ : Measure (Configuration d))
    (a b : Lattice d) : ℝ≥0∞ :=
  ∑' z, ∑ i : Fin d × Bool, μ (finitePathThrough a b z ∩ percolatesAt (z + directedStep i))

theorem finitePathBoundaryMass_le {d : ℕ} (μ : Measure (Configuration d))
    (hforest : ∀ᵐ ω ∂μ, ω.IsAcyclic) (a b : Lattice d) :
    finitePathBoundaryMass μ a b ≤
      ↑(Fintype.card (Fin d × Bool)) * finitePathVertexMass μ a b := by
  unfold finitePathBoundaryMass
  rw [← tsum_measure_finitePathThrough μ hforest, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro z
  calc
    _ ≤ ∑ _i : Fin d × Bool, μ (finitePathThrough a b z) :=
      Finset.sum_le_sum fun _ _ => measure_mono inter_subset_left
    _ = _ := by simp [nsmul_eq_mul]

theorem finitePathVertexMean_eq_toReal {d : ℕ} (μ : Measure (Configuration d))
    (a b : Lattice d) :
    finitePathVertexMean μ a b = (finitePathVertexMass μ a b).toReal := by
  unfold finitePathVertexMean finitePathVertexMass
  have hMeas : Measurable (fun ω => (finitePathVertexCount a b ω : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_finitePathVertexCount a b)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => Nat.cast_nonneg _))
    hMeas.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]

theorem integrable_finitePathVertexCount_of_mass_ne_top {d : ℕ} (μ : Measure (Configuration d))
    (a b : Lattice d) (h : finitePathVertexMass μ a b ≠ ⊤) :
    Integrable (fun ω => (finitePathVertexCount a b ω : ℝ)) μ := by
  have hMeas : Measurable (fun ω => (finitePathVertexCount a b ω : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_finitePathVertexCount a b)
  refine ⟨hMeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_natCast, ENNReal.ofReal_natCast] using (lt_top_iff_ne_top.mpr h)


/-- The two exact identities use extended nonnegative expectations and sums to
state their meaning before summability has been established. -/
structure ExactCutIdentities {d : ℕ} (β : ℝ) (μ : Measure (Configuration d)) where
  first : ∀ x, μ (sameInfinite 0 x) = ENNReal.ofReal β * finitePathBoundaryMass μ 0 x
  second : ∀ x, finitePathVertexMass μ 0 x = μ (sameFinite 0 x) + ENNReal.ofReal β *
    ∑' u, ∑ i : Fin d × Bool, μ (twoFinite 0 u (u + directedStep i) x)

/-- Once the sum for the second cut is summable, the finite path vertex
count is integrable. The first identity gives a real upper bound, and
the second remains an equality of real expectations. -/
theorem ExactCutIdentities.real_bounds {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    [IsFiniteMeasure μ] (H : ExactCutIdentities β μ) (hβ : 0 ≤ β)
    (hforest : ∀ᵐ ω ∂μ, ω.IsAcyclic) (x : Lattice d)
    (hpair : Summable (fun u : Lattice d =>
      ∑ i : Fin d × Bool, μ.real (twoFinite 0 u (u + directedStep i) x))) :
    infiniteTwoPoint μ 0 x ≤ (Fintype.card (Fin d × Bool) : ℝ) * β * finitePathVertexMean μ 0 x ∧
    finitePathVertexMean μ 0 x = finiteTwoPoint μ 0 x + β *
      ∑' u, ∑ i : Fin d × Bool, μ.real (twoFinite 0 u (u + directedStep i) x) := by
  let f (u : Lattice d) (i : Fin d × Bool) := μ.real (twoFinite 0 u (u + directedStep i) x)
  have hfNN (u : Lattice d) (i : Fin d × Bool) : 0 ≤ f u i := measureReal_nonneg
  have hsum : (∑' u, ∑ i : Fin d × Bool, μ (twoFinite 0 u (u + directedStep i) x)) =
      ENNReal.ofReal (∑' u, ∑ i : Fin d × Bool, f u i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun u => Finset.sum_nonneg (fun i _ => hfNN u i)) hpair]
    apply tsum_congr
    intro u
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hfNN u i)]
    exact Finset.sum_congr rfl (fun i _ => (ofReal_measureReal (measure_ne_top _ _)).symm)
  have hsumNN : 0 ≤ ∑' u, ∑ i, f u i :=
    tsum_nonneg (fun u => Finset.sum_nonneg (fun i _ => hfNN u i))
  have hFiniteNonneg : 0 ≤ finiteTwoPoint μ 0 x := measureReal_nonneg
  have hFinite :
      finitePathVertexMass μ 0 x =
        ENNReal.ofReal (finiteTwoPoint μ 0 x + β * ∑' u, ∑ i, f u i) := by
    rw [H.second x, hsum, ENNReal.ofReal_add hFiniteNonneg (mul_nonneg hβ hsumNN),
      ENNReal.ofReal_mul hβ, finiteTwoPoint, ofReal_measureReal (measure_ne_top _ _)]
  have hPathFinite : finitePathVertexMass μ 0 x ≠ ⊤ := by rw [hFinite]; exact ENNReal.ofReal_ne_top
  have hboundary : finitePathBoundaryMass μ 0 x ≤
      (Fintype.card (Fin d × Bool) : ℝ≥0∞) * finitePathVertexMass μ 0 x :=
    finitePathBoundaryMass_le μ hforest 0 x
  have hmajorFinite :
      (Fintype.card (Fin d × Bool) : ℝ≥0∞) * finitePathVertexMass μ 0 x ≠ ⊤ :=
    ENNReal.mul_ne_top (by exact ENNReal.natCast_ne_top _) hPathFinite
  have hboundReal := (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top hmajorFinite hboundary) hmajorFinite).mpr hboundary
  constructor
  · change (μ (sameInfinite 0 x)).toReal ≤ _
    rw [H.first x, ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ, finitePathVertexMean_eq_toReal]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hboundReal
    apply (mul_le_mul_of_nonneg_left hboundReal hβ).trans
    exact le_of_eq (by ring)
  · rw [finitePathVertexMean_eq_toReal, hFinite,
      ENNReal.toReal_ofReal (add_nonneg hFiniteNonneg (mul_nonneg hβ hsumNN))]

end ArborealGas
