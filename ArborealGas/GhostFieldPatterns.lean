import ArborealGas.MarkedTorus
import ArborealGas.JointMarkMoments

/-! # Weighted ghost insertion for test moments -/

namespace ArborealGas

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev GoodGhost (H : SimpleGraph V) (G : SimpleGraph (Option V)) : Prop :=
  torusBulk G ≤ H ∧ G.IsAcyclic

omit [Fintype V] [DecidableEq V] in
private theorem goodGhost_bulk_acyclic {H : SimpleGraph V} {G : SimpleGraph (Option V)}
    (hG : GoodGhost H G) : (torusBulk G).IsAcyclic :=
  fun _ p hp => hG.2 (p.map (bulkEmbedding G).toHom) (hp.map (bulkEmbedding G).injective)

private theorem add_test_marks {H : SimpleGraph V} {G : SimpleGraph (Option V)}
    {S : Finset V} (hG : GoodGhost H G) (hS : torusSitePattern S G) :
    GoodGhost H (setGhostMarks (torusBulk G) (ghostMarks G ∪ S)) := by
  refine ⟨hG.1, ?_⟩
  apply isAcyclic_setGhostMarks _ _ (goodGhost_bulk_acyclic hG)
  intro a b ha hb hab
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact torusGhostMark_unique hG.2 hab (mem_ghostMarks.mp ha) (mem_ghostMarks.mp hb)
  · exact (hS.1 _ hb _ hab.symm (mem_ghostMarks.mp ha)).elim
  · exact (hS.1 _ ha _ hab (mem_ghostMarks.mp hb)).elim
  · exact hS.2 _ ha _ hb hab

private theorem delete_test_marks {H : SimpleGraph V} {G : SimpleGraph (Option V)}
    {S : Finset V} (hG : GoodGhost H G) (hS : S ⊆ ghostMarks G) :
    GoodGhost H (setGhostMarks (torusBulk G) (ghostMarks G \ S)) ∧
      torusSitePattern S (setGhostMarks (torusBulk G) (ghostMarks G \ S)) := by
  refine ⟨⟨hG.1, ?_⟩, ?_⟩
  · apply isAcyclic_setGhostMarks _ _ (goodGhost_bulk_acyclic hG)
    intro a b ha hb hab
    exact torusGhostMark_unique hG.2 hab (mem_ghostMarks.mp (Finset.mem_sdiff.mp ha).1)
      (mem_ghostMarks.mp (Finset.mem_sdiff.mp hb).1)
  · constructor
    · intro a ha
      apply (unmarked_setGhostMarks _ _ _).mpr
      intro b hb hab
      obtain ⟨hbm, hbs⟩ := Finset.mem_sdiff.mp hb
      exact hbs ((torusGhostMark_unique hG.2 hab (mem_ghostMarks.mp (hS ha))
        (mem_ghostMarks.mp hbm)) ▸ ha)
    · intro a ha b hb hab
      exact torusGhostMark_unique hG.2 hab (mem_ghostMarks.mp (hS ha)) (mem_ghostMarks.mp (hS hb))

private noncomputable def goodGhostSamples (H : SimpleGraph V)
    (event : SimpleGraph (Option V) → Prop) : Finset (SimpleGraph (Option V)) := by
  classical
  exact Finset.univ.filter (fun G => GoodGhost H G ∧ event G)

@[simp] private theorem mem_goodGhostSamples (H : SimpleGraph V)
    {event : SimpleGraph (Option V) → Prop} {G : SimpleGraph (Option V)} :
    G ∈ goodGhostSamples H event ↔ GoodGhost H G ∧ event G := by
  simp [goodGhostSamples]

private theorem sum_goodGhostSamples (H : SimpleGraph V)
    (event : SimpleGraph (Option V) → Prop) (f : SimpleGraph (Option V) → ℝ)
    (hzero : ∀ G, ¬ GoodGhost H G → f G = 0) :
    (∑ G ∈ goodGhostSamples H event, f G) = (∑ G, by classical exact if event G then f G else 0) := by
  classical
  unfold goodGhostSamples
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro G _
  by_cases hG : GoodGhost H G
  · by_cases he : event G
    · rw [if_pos (And.intro hG he), if_pos he]
    · rw [if_neg (fun h => he h.2), if_neg he]
  · simp [hzero G hG]

/-- Weighted sum for the event that the test sites are in distinct
unmarked components of the given finite bulk host. -/
noncomputable def ghostPatternWeight (H : SimpleGraph V) (w : Sym2 V → ℝ) (t : V → ℝ)
    (S : Finset V) : ℝ :=
  ∑ G ∈ goodGhostSamples H (torusSitePattern S), ghostForestWeight H w t G

/-- The distinct unmarked component probability under an inhomogeneous field. -/
noncomputable def ghostPatternProbability (H : SimpleGraph V) (w : Sym2 V → ℝ) (t : V → ℝ)
    (S : Finset V) : ℝ := ghostPatternWeight H w t S / ghostPatternWeight H w t ∅

@[simp] theorem ghostPatternWeight_empty (H : SimpleGraph V) (w : Sym2 V → ℝ) (t : V → ℝ) :
    ghostPatternWeight H w t ∅ = ∑ G : SimpleGraph (Option V), ghostForestWeight H w t G := by
  classical
  unfold ghostPatternWeight
  rw [sum_goodGhostSamples H (torusSitePattern ∅) _ (by
    intro G hG
    exact if_neg hG)]
  simp [torusSitePattern]

theorem ghostPatternWeight_empty_pos (H : SimpleGraph V) (w : Sym2 V → ℝ) (t : V → ℝ)
    (hw : ∀ s, 0 ≤ w s) (ht : ∀ a, 0 ≤ t a) : 0 < ghostPatternWeight H w t ∅ := by
  classical
  rw [ghostPatternWeight_empty]
  let f := ghostForestWeight H w t
  have hnonneg (G : SimpleGraph (Option V)) : 0 ≤ f G := by
    unfold f ghostForestWeight
    split
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ => hw _) (Finset.prod_nonneg fun _ _ => ht _)
    · rfl
  have hf : f ⊥ = 1 := by
    have hbulk : torusBulk (⊥ : SimpleGraph (Option V)) = ⊥ := rfl
    have he : (torusBulk (⊥ : SimpleGraph (Option V))).edgeFinset = ∅ := by
      ext s
      simp only [SimpleGraph.mem_edgeFinset, hbulk, SimpleGraph.edgeSet_bot,
        Set.mem_empty_iff_false, Finset.not_mem_empty]
    simp [f, ghostForestWeight, ghostMarks]
    simp only [he, Finset.prod_empty]
    rw [hbulk, if_pos bot_le]
  exact (show 0 < f ⊥ by simp [hf]).trans_le
    (Finset.single_le_sum (fun G _ => hnonneg G) (Finset.mem_univ ⊥))

/-- Insert one mark at every test site and give those marks unit weight.
Deleting just those marks recovers the original weighted forest. -/
theorem ghostPatternWeight_eq_test_sum (H : SimpleGraph V) (w : Sym2 V → ℝ) (t : V → ℝ)
    (S : Finset V) :
    ghostPatternWeight H w t S =
      ∑ G, by classical exact if S ⊆ ghostMarks G then ghostForestWeight H w (fun _ => 1) G *
        ∏ a ∈ ghostMarks G \ S, t a else 0 := by
  classical
  let frest (G : SimpleGraph (Option V)) :=
    ghostForestWeight H w (fun _ => 1) G * ∏ a ∈ ghostMarks G \ S, t a
  trans ∑ G ∈ goodGhostSamples H (fun G => S ⊆ ghostMarks G), frest G
  · unfold ghostPatternWeight
    let add (G : SimpleGraph (Option V)) := setGhostMarks (torusBulk G) (ghostMarks G ∪ S)
    let remove (G : SimpleGraph (Option V)) := setGhostMarks (torusBulk G) (ghostMarks G \ S)
    have hback (G : SimpleGraph (Option V)) (hS : torusSitePattern S G) : remove (add G) = G := by
      have hdisjoint : Disjoint (ghostMarks G) S := Finset.disjoint_left.mpr
        (fun a ha hs => hS.1 a hs a Reachable.rfl (mem_ghostMarks.mp ha))
      have he : (ghostMarks G ∪ S) \ S = ghostMarks G := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h₁, h₂⟩ => h₁.resolve_right h₂,
          fun ha => ⟨Or.inl ha, Finset.disjoint_left.mp hdisjoint ha⟩⟩
      simp [add, remove, he]
    refine Finset.sum_bij (fun G _ => add G) ?_ ?_ ?_ ?_
    · intro G hg
      obtain ⟨hg, hp⟩ := (mem_goodGhostSamples H).mp hg
      exact (mem_goodGhostSamples H).mpr ⟨add_test_marks hg hp, by simp [add]⟩
    · intro G hg J hj he
      exact (hback G ((mem_goodGhostSamples H).mp hg).2).symm.trans
        ((congrArg remove he).trans (hback J ((mem_goodGhostSamples H).mp hj).2))
    · intro J hj
      obtain ⟨hj, hs⟩ := (mem_goodGhostSamples H).mp hj
      refine ⟨remove J, (mem_goodGhostSamples H).mpr (delete_test_marks hj hs), ?_⟩
      have he : (ghostMarks J \ S) ∪ S = ghostMarks J := by
        ext a
        simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ha => ha.elim And.left (fun ha => hs ha),
          fun ha => if h : a ∈ S then Or.inr h else Or.inl ⟨ha, h⟩⟩
      simp [add, remove, he]
    · intro G hg
      obtain ⟨hg, hp⟩ := (mem_goodGhostSamples H).mp hg
      have hadd : GoodGhost H (add G) := add_test_marks hg hp
      change ghostForestWeight H w t G = ghostForestWeight H w (fun _ => 1) (add G) *
        ∏ a ∈ ghostMarks (add G) \ S, t a
      rw [show ghostMarks (add G) \ S = ghostMarks G from by
        have he := congrArg ghostMarks (hback G hp)
        simpa only [remove, ghostMarks_setGhostMarks] using he]
      simp only [ghostForestWeight, if_pos hg, if_pos hadd, Finset.prod_const, one_pow, mul_one]
      rfl
  · rw [sum_goodGhostSamples H (fun G => S ⊆ ghostMarks G) frest (by
      intro G hG
      simp [frest, ghostForestWeight, if_neg hG])]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hG : S ⊆ ghostMarks G <;> simp [frest, hG]

/-- Inserting the test marks supplies one factor of their actual field
per site. Both sides are unnormalized so zero test fields are allowed. -/
theorem ghostPatternWeight_mul_test_field (H : SimpleGraph V) (w : Sym2 V → ℝ) (t : V → ℝ)
    (S : Finset V) :
    (∏ a ∈ S, t a) * ghostPatternWeight H w t S =
      ∑ G, by classical exact if S ⊆ ghostMarks G then ghostForestWeight H w t G else 0 := by
  classical
  rw [ghostPatternWeight_eq_test_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G _
  by_cases hs : S ⊆ ghostMarks G
  · simp only [if_pos hs]
    have he : (∏ a ∈ S, t a) * (∏ a ∈ ghostMarks G \ S, t a) =
        ∏ a ∈ ghostMarks G, t a := (mul_comm _ _).trans (Finset.prod_sdiff hs)
    change (∏ a ∈ S, t a) * (ghostForestWeight H w (fun _ => 1) G *
      ∏ a ∈ ghostMarks G \ S, t a) = ghostForestWeight H w t G
    rw [mul_left_comm, he]
    unfold ghostForestWeight
    split <;> simp
  · simp [hs]

/-- The field on a test site contributes no weight to the event that
each tested component is unmarked. -/
theorem ghostPatternWeight_field_congr (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (t t' : V → ℝ) (S : Finset V) (h : ∀ a ∉ S, t a = t' a) :
    ghostPatternWeight H w t S = ghostPatternWeight H w t' S := by
  classical
  unfold ghostPatternWeight
  apply Finset.sum_congr rfl
  intro G hG
  have hp := (mem_goodGhostSamples H).mp hG
  simp only [ghostForestWeight, if_pos hp.1]
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  exact h a (fun haS => hp.2.1 a haS a Reachable.rfl (mem_ghostMarks.mp ha))

private theorem ghostMarkMass_average (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (f : Finset V → ℝ) :
    (∑ A, ghostMarkMass H w (fun _ => 1) A * f A) =
      (∑ G : SimpleGraph (Option V), ghostForestWeight H w (fun _ => 1) G * f (ghostMarks G)) /
        (∑ G : SimpleGraph (Option V), ghostForestWeight H w (fun _ => 1) G) := by
  classical
  simp only [ghostMarkMass, div_mul_eq_mul_div₀, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G _
  rw [Finset.sum_ite_eq]
  simp

/-- Actual test moments of the joint ghost law. The product of test
weights multiplies the weighted pattern event at the background field
`b + e + Δ*r`. The unit-field partition function normalizes the original
simple ghost forest law. -/
theorem jointGhostMarkCoefficient_testPattern (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (b e Δ : V → ℝ) (r : ℝ) (S : Finset V) :
    testMarkMoment (jointMarkCoefficient (ghostMarkMass H w (fun _ => 1)) b e Δ) r S =
      (∏ a ∈ S, e a) * ghostPatternWeight H w (fun a => b a + e a + Δ a * r) S /
        (∑ G : SimpleGraph (Option V), ghostForestWeight H w (fun _ => 1) G) := by
  classical
  rw [testMarkMoment_jointMarkCoefficient, ghostPatternWeight_eq_test_sum, mul_div_assoc]
  congr 1
  let f (A : Finset V) := if S ⊆ A then ∏ a ∈ A \ S, (b a + e a + Δ a * r) else 0
  calc
    _ = ∑ A, ghostMarkMass H w (fun _ => 1) A * f A := by
      apply Finset.sum_congr rfl
      intro A _
      simp only [f, mul_ite, mul_zero]
    _ = _ := by
      rw [ghostMarkMass_average]
      congr 1
      apply Finset.sum_congr rfl
      intro G _
      by_cases hg : S ⊆ ghostMarks G <;> simp [f, hg]

end ArborealGas
