import ArborealGas.StrongRayleigh
import ArborealGas.Marks

/-! # From the forest star marginal to the periodic product inequality -/

namespace ArborealGas

open SimpleGraph
open scoped BigOperators

variable (scale : TorusScale) (d n : ℕ) (β h : ℝ)

private abbrev GoodTorus (G : SimpleGraph (Option (TorusSite scale d n))) : Prop :=
  G ≤ markedTorusGraph scale d n ∧ G.IsAcyclic

/-- The event that the tested sites are in distinct unmarked bulk components. -/
def torusSitePattern {V : Type*} (S : Finset V) (G : SimpleGraph (Option V)) : Prop :=
  (∀ a ∈ S, torusUnmarked G a) ∧
    ∀ a ∈ S, ∀ b ∈ S, (torusBulk G).Reachable a b → a = b

/-- The probability of a pattern on the torus coordinates themselves. -/
noncomputable def torusSitePatternProbability (S : Finset (TorusSite scale d n)) : ℝ :=
  torusProbability scale d n β h (torusSitePattern S)

theorem periodicPattern_eq_torusSitePatternProbability
    (S : Finset (Lattice d)) (hS : Set.InjOn (torusSite scale n) (↑S : Set (Lattice d))) :
    periodicPattern scale d β h n S =
      torusSitePatternProbability scale d n β h (S.image (torusSite scale n)) := by
  classical
  unfold periodicPattern torusSitePatternProbability
  congr 1
  funext G
  apply propext
  constructor
  · rintro ⟨hu, hd⟩
    constructor
    · rintro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact hu _ hb
    · rintro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact congrArg _ (hd _ hu _ hv hab)
  · rintro ⟨hu, hd⟩
    refine ⟨fun a ha => hu _ (Finset.mem_image_of_mem _ ha), ?_⟩
    intro a ha b hb hab
    exact hS ha hb (hd _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hab)

private theorem markedTorus_sub_of_bulk_sub (G : SimpleGraph (TorusSite scale d n))
    (M : Finset (TorusSite scale d n)) (H : G ≤ torusGraph scale d n) :
    setGhostMarks G M ≤ markedTorusGraph scale d n := by
  intro a b hab
  cases a <;> cases b
  · exact hab
  · trivial
  · trivial
  · exact H hab

private theorem bulk_acyclic {V : Type*} [DecidableEq V] {G : SimpleGraph (Option V)} (hG : G.IsAcyclic) :
    (torusBulk G).IsAcyclic :=
  fun _ p hp => hG (p.map (bulkEmbedding G).toHom) (hp.map (bulkEmbedding G).injective)

private theorem markedTorus_add_marks {G : SimpleGraph (Option (TorusSite scale d n))}
    {S : Finset (TorusSite scale d n)} (hG : GoodTorus scale d n G)
    (hS : torusSitePattern S G) :
    GoodTorus scale d n (setGhostMarks (torusBulk G) (ghostMarks G ∪ S)) := by
  refine ⟨markedTorus_sub_of_bulk_sub scale d n _ _ (fun _ _ hab => hG.1 hab), ?_⟩
  apply isAcyclic_setGhostMarks _ _ (bulk_acyclic hG.2)
  intro a b ha hb hab
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact torusGhostMark_unique hG.2 hab (mem_ghostMarks.mp ha) (mem_ghostMarks.mp hb)
  · exact (hS.1 _ hb _ hab.symm (mem_ghostMarks.mp ha)).elim
  · exact (hS.1 _ ha _ hab (mem_ghostMarks.mp hb)).elim
  · exact hS.2 _ ha _ hb hab

private theorem markedTorus_remove_marks {G : SimpleGraph (Option (TorusSite scale d n))}
    {S : Finset (TorusSite scale d n)} (hG : GoodTorus scale d n G)
    (hS : S ⊆ ghostMarks G) :
    GoodTorus scale d n (setGhostMarks (torusBulk G) (ghostMarks G \ S)) ∧
      torusSitePattern S (setGhostMarks (torusBulk G) (ghostMarks G \ S)) := by
  refine ⟨⟨markedTorus_sub_of_bulk_sub scale d n _ _ (fun _ _ hab => hG.1 hab), ?_⟩, ?_⟩
  · apply isAcyclic_setGhostMarks _ _ (bulk_acyclic hG.2)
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

private theorem pattern_disjoint_marks {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph (Option V)} {S : Finset V} (hS : torusSitePattern S G) :
    Disjoint (ghostMarks G) S :=
  Finset.disjoint_left.mpr (fun a hM hS' => hS.1 a hS' a Reachable.rfl (mem_ghostMarks.mp hM))

private noncomputable def torusGoodFilter
    (event : SimpleGraph (Option (TorusSite scale d n)) → Prop) :
    Finset (SimpleGraph (Option (TorusSite scale d n))) := by
  classical
  exact Finset.univ.filter (fun G => GoodTorus scale d n G ∧ event G)

@[simp] private theorem mem_torusGoodFilter
    {event : SimpleGraph (Option (TorusSite scale d n)) → Prop}
    {G : SimpleGraph (Option (TorusSite scale d n))} :
    G ∈ torusGoodFilter scale d n event ↔ GoodTorus scale d n G ∧ event G := by
  simp [torusGoodFilter]

private theorem torusGood_probability (event : SimpleGraph (Option (TorusSite scale d n)) → Prop) :
    torusProbability scale d n β h event =
      (∑ G ∈ torusGoodFilter scale d n event,
        torusForestWeight scale d n β h G) / torusPartition scale d n β h := by
  classical
  unfold torusProbability torusGoodFilter
  congr 1
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro G _
  by_cases hG : GoodTorus scale d n G
  · by_cases he : event G
    · have hmem : GoodTorus scale d n G ∧ event G := ⟨hG, he⟩
      rw [if_pos he, if_pos hmem]
    · have hmem : ¬ (GoodTorus scale d n G ∧ event G) := fun h => he h.2
      rw [if_neg he, if_neg hmem]
  · have hzero : torusForestWeight scale d n β h G = 0 := by
      unfold torusForestWeight
      exact if_neg hG
    simp [hzero]

/-- Adding prescribed ghost edges gives a weighted bijection from
distinct unmarked bulk components to the event that all those marks occur. -/
theorem torusAllMarks_probability (hh : 0 < h) (S : Finset (TorusSite scale d n)) :
    torusProbability scale d n β h (fun G => S ⊆ ghostMarks G) =
      h ^ S.card * torusSitePatternProbability scale d n β h S := by
  classical
  unfold torusSitePatternProbability
  rw [torusGood_probability scale d n β h, torusGood_probability scale d n β h, ← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  symm
  let f := fun G : SimpleGraph (Option (TorusSite scale d n)) =>
    setGhostMarks (torusBulk G) (ghostMarks G ∪ S)
  let f' := fun G : SimpleGraph (Option (TorusSite scale d n)) =>
    setGhostMarks (torusBulk G) (ghostMarks G \ S)
  have hInv (G : SimpleGraph (Option (TorusSite scale d n))) (hG : torusSitePattern S G) :
      f' (f G) = G := by
    have hd := pattern_disjoint_marks hG
    have he : (ghostMarks G ∪ S) \ S = ghostMarks G := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h₁, h₂⟩ => h₁.resolve_right h₂,
        fun ha => ⟨Or.inl ha, Finset.disjoint_left.mp hd ha⟩⟩
    simp [f, f', he]
  refine Finset.sum_bij (fun G _ => f G) ?_ ?_ ?_ ?_
  · intro G hg
    have h := (mem_torusGoodFilter scale d n).mp hg
    exact (mem_torusGoodFilter scale d n).mpr ⟨markedTorus_add_marks scale d n h.1 h.2,
      by simp [f]⟩
  · intro G hG G' hG' h
    exact (hInv G ((mem_torusGoodFilter scale d n).mp hG).2).symm.trans
      ((congrArg f' h).trans (hInv G' ((mem_torusGoodFilter scale d n).mp hG').2))
  · intro J hJ
    have hj := (mem_torusGoodFilter scale d n).mp hJ
    have hj' := markedTorus_remove_marks scale d n hj.1 hj.2
    refine ⟨f' J, (mem_torusGoodFilter scale d n).mpr hj', ?_⟩
    have he : (ghostMarks J \ S) ∪ S = ghostMarks J := by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      refine ⟨fun ha => ha.elim And.left (fun ha => hj.2 ha), fun ha => ?_⟩
      by_cases hs : a ∈ S
      · exact Or.inr hs
      · exact Or.inl ⟨ha, hs⟩
    simp [f, f', he]
  · intro G hg
    obtain ⟨hg, hpat⟩ := (mem_torusGoodFilter scale d n).mp hg
    have hf := markedTorus_add_marks scale d n hg hpat
    have hcount : (ghostMarks (f G)).card = (ghostMarks G).card + S.card := by
      simp [f, Finset.card_union_of_disjoint (pattern_disjoint_marks hpat)]
    simpa only [torusForestWeight, show G ≤ markedTorusGraph scale d n ∧ G.IsAcyclic from hg,
      show f G ≤ markedTorusGraph scale d n ∧ (f G).IsAcyclic from hf, if_true]
      using (show
      h ^ S.card * ((max 0 β) ^ (torusBulk G).edgeSet.ncard * (max 0 h) ^ (ghostMarks G).card) =
      (max 0 β) ^ (torusBulk (f G)).edgeSet.ncard * (max 0 h) ^ (ghostMarks (f G)).card by
        rw [hcount, show torusBulk (f G) = torusBulk G from rfl, max_eq_right hh.le, pow_add]
        ring)

/-- The marginal mass of the torus ghost-edge configuration. -/
noncomputable def torusMarkMass (A : Finset (TorusSite scale d n)) : ℝ :=
  torusProbability scale d n β h (fun G => ghostMarks G = A)

theorem torusMarkMass_nonneg (A : Finset (TorusSite scale d n)) : 0 ≤ torusMarkMass scale d n β h A :=
  (torusProbability_range scale d n β h _).1

theorem markExpectation_torusMarkMass (f : Finset (TorusSite scale d n) → ℝ) :
    markExpectation (torusMarkMass scale d n β h) f =
      (∑ G, torusForestWeight scale d n β h G * f (ghostMarks G)) /
        torusPartition scale d n β h := by
  classical
  unfold markExpectation torusMarkMass torusProbability
  simp only [div_mul_eq_mul_div₀]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G _
  rw [Finset.sum_ite_eq]
  simp

theorem torusMarkMass_sum : (∑ A, torusMarkMass scale d n β h A) = 1 := by
  calc
    (∑ A, torusMarkMass scale d n β h A) =
        markExpectation (torusMarkMass scale d n β h) (fun _ => 1) := by simp [markExpectation]
    _ = _ := by
      rw [markExpectation_torusMarkMass]
      simp only [mul_one]
      change torusPartition scale d n β h / torusPartition scale d n β h = 1
      exact div_self (torusPartition_pos scale d n β h).ne'

theorem markExpectation_torus_allMarked (S : Finset (TorusSite scale d n)) :
    markExpectation (torusMarkMass scale d n β h) (allMarked S) =
      torusProbability scale d n β h (fun G => S ⊆ ghostMarks G) := by
  classical
  rw [markExpectation_torusMarkMass]
  unfold torusProbability allMarked
  congr 1
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro G _
  by_cases hS : S ⊆ ghostMarks G <;> simp [hS]

theorem torusForestWeight_eq_weightedGhostForest
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (G : SimpleGraph (Option (TorusSite scale d n))) :
    torusForestWeight scale d n β h G =
      ghostForestWeight (torusGraph scale d n) (fun _ => β) (fun _ => h) G := by
  classical
  have hg : G ≤ markedTorusGraph scale d n ↔ torusBulk G ≤ torusGraph scale d n := by
    constructor
    · intro hG a b e
      exact hG e
    · intro hG
      rw [← setGhostMarks_bulk_marks G]
      exact markedTorus_sub_of_bulk_sub scale d n _ _ hG
  have hcard : ((torusBulk G).edgeFinset.card : ℕ) = (torusBulk G).edgeSet.ncard := by
    rw [← Set.ncard_coe_Finset]
    congr 1
    exact SimpleGraph.coe_edgeFinset (torusBulk G)
  simp only [torusForestWeight, ghostForestWeight, hg, Finset.prod_const, hcard,
    max_eq_right hβ, max_eq_right hh]
  rfl

theorem torusMarkMass_stronglyRayleigh (S : WeightedForestStarStability) (hβ : 0 < β) (hh : 0 < h) :
    StronglyRayleigh (torusMarkMass scale d n β h) := by
  have heq : torusMarkMass scale d n β h =
      ghostMarkMass (torusGraph scale d n) (fun _ => β) (fun _ => h) := by
    funext A
    simp_rw [torusMarkMass, torusProbability, torusPartition, torusForestWeight_eq_weightedGhostForest scale d n β h hβ.le hh.le]
    unfold ghostMarkMass
    congr 1
    apply Finset.sum_congr (by ext G; simp)
    intro G _
    rfl
  rw [heq]
  exact S _ _ _ _ (fun _ _ => hβ) (fun _ => hh)

/-- Disjoint coordinate tests have the product bound by negative
association of the full mark law and the exact ghost-insertion identity. -/
theorem torusSitePattern_product (S : WeightedForestStarStability)
    (N : StrongRayleighNegativeAssociation) (hβ : 0 < β) (hh : 0 < h)
    {U W : Finset (TorusSite scale d n)} (hdj : Disjoint U W) :
    torusSitePatternProbability scale d n β h (U ∪ W) ≤
      torusSitePatternProbability scale d n β h U * torusSitePatternProbability scale d n β h W := by
  classical
  have hloc (A : Finset (TorusSite scale d n)) :
      ∀ X Y, X ∩ A = Y ∩ A → allMarked A X = allMarked A Y := by
    intro X Y hXY
    have he : A ⊆ X ↔ A ⊆ Y := by
      have hsub (Z : Finset (TorusSite scale d n)) : A ⊆ Z ↔ Z ∩ A = A := by
        rw [Finset.inter_comm, Finset.inter_eq_left]
      simp only [hsub, hXY]
    simp [allMarked, he]
  have hneg := N _ _ (torusMarkMass_nonneg scale d n β h) (torusMarkMass_sum scale d n β h)
    (torusMarkMass_stronglyRayleigh scale d n β h S hβ hh) U W hdj
    (allMarked U) (allMarked W) (fun _ _ => allMarked_le) (fun _ _ => allMarked_le)
    (hloc U) (hloc W)
  have heq : (fun A => allMarked U A * allMarked W A) = allMarked (U ∪ W) := by
    funext A
    by_cases hu : U ⊆ A <;> by_cases hw : W ⊆ A <;>
      simp [allMarked, Finset.union_subset_iff, hu, hw]
  rw [heq] at hneg
  simp_rw [markExpectation_torus_allMarked, torusAllMarks_probability scale d n β h hh] at hneg
  have hpos : 0 < h ^ (U.card + W.card) := pow_pos hh _
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  rw [Finset.card_union_of_disjoint hdj] at hneg
  convert hneg using 1
  rw [pow_add]
  ring

/-- The lattice-labelled pattern inherits the coordinate product inequality
as soon as its sites are distinct after projection to the torus. -/
theorem periodicPattern_product_of_injOn (S : WeightedForestStarStability)
    (N : StrongRayleighNegativeAssociation) (hβ : 0 < β) (hh : 0 < h)
    {U W : Finset (Lattice d)} (hdj : Disjoint U W)
    (hinj : Set.InjOn (torusSite scale n) (↑(U ∪ W) : Set (Lattice d))) :
    periodicPattern scale d β h n (U ∪ W) ≤
      periodicPattern scale d β h n U * periodicPattern scale d β h n W := by
  classical
  have hu : Set.InjOn (torusSite scale n) (↑U : Set (Lattice d)) :=
    hinj.mono (fun _ ha => Finset.mem_union_left _ ha)
  have hw : Set.InjOn (torusSite scale n) (↑W : Set (Lattice d)) :=
    hinj.mono (fun _ ha => Finset.mem_union_right _ ha)
  have hdj' : Disjoint (U.image (torusSite scale n)) (W.image (torusSite scale n)) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨u, hu', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw', heq⟩ := Finset.mem_image.mp hb
    have hwu := hinj (Finset.mem_union_right _ hw') (Finset.mem_union_left _ hu') heq
    exact Finset.disjoint_left.mp hdj hu' (hwu ▸ hw')
  rw [periodicPattern_eq_torusSitePatternProbability scale d n β h _ hinj,
    periodicPattern_eq_torusSitePatternProbability scale d n β h _ hu,
    periodicPattern_eq_torusSitePatternProbability scale d n β h _ hw, Finset.image_union]
  exact torusSitePattern_product scale d n β h S N hβ hh hdj'

end ArborealGas
