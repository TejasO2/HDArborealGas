import ArborealGas.RetainedPressure
import ArborealGas.FiniteFieldExpansion
import ArborealGas.FinitePartitionPressure
import ArborealGas.MarkedForest

/-! # The pressure cost of restoring the deleted torus edges -/

namespace ArborealGas

open SimpleGraph
open scoped BigOperators Sym2
attribute [local instance] Classical.propDecidable

private noncomputable def ghostGraphEquiv (V : Type*) [Fintype V] :
    SimpleGraph (Option V) ≃ (SimpleGraph V × Finset V) where
  toFun G := (torusBulk G, ghostMarks G)
  invFun p := setGhostMarks p.1 p.2
  left_inv := setGhostMarks_bulk_marks
  right_inv p := by simp

private theorem setGhostMarks_le_torus_iff (scale : TorusScale) {d n : ℕ}
    (G : SimpleGraph (TorusSite scale d n)) (M : Finset (TorusSite scale d n)) :
    setGhostMarks G M ≤ markedTorusGraph scale d n ↔ G ≤ torusGraph scale d n := by
  constructor
  · intro h a b hab
    exact h (show (setGhostMarks G M).Adj (some a) (some b) from hab)
  · intro h a b hab
    cases a <;> cases b
    · exact hab
    · trivial
    · trivial
    · exact h hab

private theorem setGhostMarks_acyclic_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M : Finset V) : (setGhostMarks G M).IsAcyclic ↔
      G.IsAcyclic ∧ (↑M : Set V).InjOn G.connectedComponentMk := by
  constructor
  · intro h
    constructor
    · intro a p hp
      let e := bulkEmbedding (setGhostMarks G M)
      exact h (p.map e.toHom) (hp.map e.injective)
    · intro a ha b hb he
      rw [SimpleGraph.ConnectedComponent.eq] at he
      exact torusGhostMark_unique h he ha hb
  · rintro ⟨hG,hM⟩
    apply isAcyclic_setGhostMarks G M hG
    intro a b ha hb he
    exact hM ha hb (SimpleGraph.ConnectedComponent.eq.mpr he)

private theorem sum_torusForestWeight_marks (scale : TorusScale) {d n : ℕ}
    {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (G : SimpleGraph (TorusSite scale d n)) :
    (∑ M : Finset (TorusSite scale d n), torusForestWeight scale d n β h (setGhostMarks G M)) =
    if G ≤ torusGraph scale d n ∧ G.IsAcyclic then
      β ^ G.edgeSet.ncard * classFieldWeight Finset.univ G.connectedComponentMk h else 0 := by
  classical
  simp only [torusForestWeight, setGhostMarks_le_torus_iff, setGhostMarks_acyclic_iff,
    bulk_setGhostMarks, max_eq_right hβ, max_eq_right hh,
    show ∀ M : Finset (TorusSite scale d n),
      (Finset.univ.filter fun a => (setGhostMarks G M).Adj (some a) none) = M by
        intro M
        simpa only [ghostMarks] using ghostMarks_setGhostMarks G M]
  by_cases hG : G ≤ torusGraph scale d n ∧ G.IsAcyclic
  · rw [if_pos hG, ← sum_distinct_marks_eq_classFieldWeight Finset.univ G.connectedComponentMk h,
      Finset.powerset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hin : (↑M : Set (TorusSite scale d n)).InjOn G.connectedComponentMk <;>
      simp [hG.1, hG.2, hin]
  · have hbad (M : Finset (TorusSite scale d n)) :
        ¬ (G ≤ torusGraph scale d n ∧ G.IsAcyclic ∧ (↑M : Set _).InjOn G.connectedComponentMk) :=
      fun he => hG ⟨he.1, he.2.1⟩
    simp [hG, hbad]

private noncomputable def torusBulkLabelWeight (scale : TorusScale) (d n : ℕ) (β : ℝ)
    (B : Finset (Sym2 (Lattice d))) : ℝ :=
  if (torusBulkFromLabels scale d n B).IsAcyclic then β ^ B.card else 0

private theorem torusBulkLabelWeight_nonneg (scale : TorusScale) (d n : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Sym2 (Lattice d))) :
    0 ≤ torusBulkLabelWeight scale d n β B := by
  unfold torusBulkLabelWeight
  split_ifs <;> positivity

/-- Express the marked torus partition function as a sum over its bulk
edge labels, multiplying by the optional mark choices in every tree. -/
theorem torusPartition_eq_label_sum (scale : TorusScale) (d n : ℕ)
    {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    torusPartition scale d n β h =
      ∑ B ∈ (torusBoxEdges scale d n).powerset, torusBulkLabelWeight scale d n β B *
        classFieldWeight Finset.univ (torusBulkFromLabels scale d n B).connectedComponentMk h := by
  classical
  let W := torusForestWeight scale d n β h
  let F (G : SimpleGraph (TorusSite scale d n)) :=
    if G.IsAcyclic then β ^ G.edgeSet.ncard * classFieldWeight Finset.univ G.connectedComponentMk h else 0
  calc
    _ = ∑ P : SimpleGraph (TorusSite scale d n) × Finset (TorusSite scale d n),
      W (setGhostMarks P.1 P.2) := by
      unfold torusPartition
      exact ((ghostGraphEquiv (TorusSite scale d n)).symm.sum_comp W).symm
    _ = ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (TorusSite scale d n) => G ≤ torusGraph scale d n),
      F G := by
      rw [Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [sum_torusForestWeight_marks scale hβ hh]
      by_cases hG : G ≤ torusGraph scale d n <;> simp [F, hG]
    _ = _ := by
      symm
      refine Finset.sum_bij (fun B _ => torusBulkFromLabels scale d n B) ?_ ?_ ?_ ?_
      · intro B hB
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          torusBulkFromLabels_le scale (Finset.mem_powerset.mp hB)⟩
      · intro A hA B hB hAB
        exact torusBulkFromLabels_inj scale (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) hAB
      · intro G hG
        obtain ⟨B, hB, rfl⟩ := torusBulkFromLabels_surj scale G (Finset.mem_filter.mp hG).2
        exact ⟨B, Finset.mem_powerset.mpr hB, rfl⟩
      · intro B hB
        simp only [F, torusBulkLabelWeight, torusBulkFromLabels_ncard scale (Finset.mem_powerset.mp hB)]
        split_ifs <;> simp

private theorem torusBulkFromLabels_mono (scale : TorusScale) (d n : ℕ) :
    Monotone (torusBulkFromLabels scale d n) := fun _ _ he =>
  SimpleGraph.fromEdgeSet_mono (Set.image_mono he)

private theorem classFieldWeight_nonneg' {V X : Type*} [DecidableEq X]
    (A : Finset V) (f : V → X) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ classFieldWeight A f h := by
  classical
  unfold classFieldWeight
  exact Finset.prod_nonneg fun _ _ => by positivity

/-- The ratio of the retained wired sums is bounded by the true torus
partition ratio, with an insertion charge for the omitted bulk edges. -/
theorem wiredRetainedRatio_le_torusPartition_ratio (scale : TorusScale) (d n : ℕ)
    {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (ω : Configuration d) (hω : IsLatticeForest ω) :
    let V := boxSites d (scale.side n)
    let E := boxEdges d (scale.side n)
    let R := boxCoreEdges d (scale.side n)
    (∑ B ∈ R.powerset, wiredWeight β E B ω * wiredFieldWeight V h (replaceInterior E B ω)) /
      (∑ B ∈ R.powerset, wiredWeight β E B ω) ≤
        (1 + β) ^ ((2 * d) * (boxBoundary d (scale.side n)).card) *
          (torusPartition scale d n β h / torusPartition scale d n β 0) := by
  classical
  dsimp only
  let V := boxSites d (scale.side n)
  let E := boxEdges d (scale.side n)
  let R := boxCoreEdges d (scale.side n)
  let T := torusBoxEdges scale d n
  let F := torusBulkLabelWeight scale d n β
  let p : Finset (Sym2 (Lattice d)) → Prop := fun B => (torusBulkFromLabels scale d n B).IsAcyclic
  let Z₀ : ℝ := ∑ B ∈ R.powerset, F B
  have hRT : R ⊆ T := (boxCoreEdges_subset_boxEdges d _).trans (boxEdges_subset_torusBoxEdges scale d n)
  have hW (B : Finset (Sym2 (Lattice d))) (hBR : B ∈ R.powerset) :
      wiredWeight β E B ω = F B := wiredWeight_eq_torusBulkWeight_of_core scale β hω (Finset.mem_powerset.mp hBR)
  have hZ' : Z₀ = hereditaryPartition p (fun _ => β) R := by
    simp only [Z₀, F, torusBulkLabelWeight, hereditaryPartition, p, Finset.prod_const]
  have he : p ∅ := by simp [p, torusBulkFromLabels]
  have hZ : 0 < Z₀ := by
    rw [hZ']
    exact zero_lt_one.trans_le (hereditaryPartition_one_le p _ (fun _ => hβ) R he)
  have hN : (∑ B ∈ R.powerset, wiredWeight β E B ω * wiredFieldWeight V h (replaceInterior E B ω))
      ≤ torusPartition scale d n β h := by
    rw [torusPartition_eq_label_sum scale d n hβ hh]
    calc
      _ ≤ ∑ B ∈ R.powerset, F B * classFieldWeight Finset.univ
            (torusBulkFromLabels scale d n B).connectedComponentMk h := by
        refine Finset.sum_le_sum fun B hB => ?_
        rw [hW B hB, ← wiredFieldWeight_fromEdgeSet_eq_torusClassWeight scale
          ((Finset.mem_powerset.mp hB).trans hRT) hh]
        exact mul_le_mul_of_nonneg_left (wiredFieldWeight_replace_le_fromEdgeSet V E B hh ω)
          (torusBulkLabelWeight_nonneg scale d n hβ B)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hRT)
        (fun B _ _ => mul_nonneg (torusBulkLabelWeight_nonneg scale d n hβ B)
          (classFieldWeight_nonneg' _ _ hh))
  have hTorZ₀ : torusPartition scale d n β 0 = hereditaryPartition p (fun _ => β) T := by
    rw [torusPartition_eq_label_sum scale d n hβ le_rfl]
    simp [hereditaryPartition, torusBulkLabelWeight, p, T, classFieldWeight, Finset.prod_const]
  have hp : ∀ ⦃A B⦄, A ⊆ B → p B → p A := by
    intro A B hAB hB a w hw
    have hle := torusBulkFromLabels_mono scale d n hAB
    exact hB (w.mapLe hle) (hw.mapLe hle)
  have hDen := hereditaryPartition_union_le p (fun _ => β) (fun _ => hβ) hp R (T \ R)
  rw [Finset.sdiff_union_of_subset hRT, Finset.prod_const, ← hZ', ← hTorZ₀] at hDen
  have hP := torusPartition_pos scale d n β 0
  have hK := card_torusBoxEdges_sdiff_boxCoreEdges_le scale d n
  have hWZ : ∑ B ∈ R.powerset, wiredWeight β E B ω = Z₀ := Finset.sum_congr rfl hW
  change _ / (∑ B ∈ R.powerset, wiredWeight β E B ω) ≤ _
  rw [hWZ]
  calc
    _ ≤ torusPartition scale d n β h / Z₀ := div_le_div_of_nonneg_right hN hZ.le
    _ ≤ (1 + β) ^ (T \ R).card * (torusPartition scale d n β h / torusPartition scale d n β 0) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hZ hP]
      calc
        _ ≤ torusPartition scale d n β h * ((1 + β) ^ (T \ R).card * Z₀) :=
          mul_le_mul_of_nonneg_left hDen (torusPartition_pos scale d n β h).le
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hK)
      (div_nonneg (torusPartition_pos scale d n β h).le hP.le)

end ArborealGas
