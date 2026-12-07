import ArborealGas.Measurability

/-!
# Diffuse fields for the wired augmentation

The tilt is defined from actual components. Each finite component is its own
augmented class, and all vertices in infinite components form one augmented class.
-/

namespace ArborealGas

open MeasureTheory
open scoped BigOperators

/-- The centred lattice cube of radius r, including its boundary. -/
def diffuseCube (d r : ℕ) : Finset (Lattice d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) (r : ℤ)

theorem zero_mem_diffuseCube (d r : ℕ) : 0 ∈ diffuseCube d r := by
  simp [diffuseCube, Fintype.mem_piFinset]

theorem card_diffuseCube (d r : ℕ) : (diffuseCube d r).card = (2 * r + 1) ^ d := by
  have hcard : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp [diffuseCube, hcard]

def infiniteSites {d : ℕ} (ω : Configuration d) : Set (Lattice d) :=
  {i | ω ∈ percolatesAt i}

noncomputable def wiredAugmentedClass {d : ℕ} (ω : Configuration d) (i : Lattice d) :
    Set (Lattice d) := by
  classical
  exact if ω ∈ percolatesAt i then infiniteSites ω else tree ω i

def distinctAugmented {d : ℕ} (S : Finset (Lattice d)) : Set (Configuration d) :=
  {ω | (↑S : Set (Lattice d)).InjOn (wiredAugmentedClass ω)}

/-- The distinct-class event on which exactly one site of S belongs to the
infinite augmented class. All other designated sites occupy distinct finite trees. -/
noncomputable def diffuseInfiniteClassEvent {d : ℕ} (S : Finset (Lattice d)) :
    Set (Configuration d) :=
  {ω | ∃ i ∈ S, ω ∈ percolatesAt i ∧ ω ∈ separatedFinite (S.erase i)}

noncomputable def diffuseInfiniteClassProbability {d : ℕ} (μ : Measure (Configuration d))
    (S : Finset (Lattice d)) : ℝ :=
  μ.real (diffuseInfiniteClassEvent S)

/-- The part of the wired class of i in the support of the field. -/
noncomputable def augmentedSection {d : ℕ} (B : Finset (Lattice d)) (ω : Configuration d)
    (i : Lattice d) : Finset (Lattice d) := by
  classical
  exact B.filter (fun j => j ∈ wiredAugmentedClass ω i)

/-- Every class that meets the cube contributes one factor. The image
stores its nonempty intersection with the cube, so no factor is counted twice. -/
noncomputable def diffuseWeight {d : ℕ} (m r : ℕ) (ω : Configuration d) : ℝ := by
  classical
  let B := diffuseCube d r
  exact ∏ C ∈ B.image (augmentedSection B ω), (1 + (m : ℝ) * ((C.card : ℝ) / B.card))

/-- The probability of distinct unmarked augmented classes under the tilt
of total field mass m distributed uniformly over the radius-r cube. -/
noncomputable def diffuseLocalProbability {d : ℕ} (μ : Measure (Configuration d))
    (m r : ℕ) (S : Finset (Lattice d)) : ℝ := by
  classical
  let B := diffuseCube d r
  let unmarked := fun (ω : Configuration d) => ∏ i ∈ S,
    (1 + (m : ℝ) * (((augmentedSection B ω i).card : ℝ) / B.card))⁻¹
  exact (∫ ω, (distinctAugmented S).indicator
    (fun ω => diffuseWeight m r ω * unmarked ω) ω ∂μ) /
    (∫ ω, diffuseWeight m r ω ∂μ)

private theorem tree_eq_of_mem {d : ℕ} (ω : Configuration d) {a b : Lattice d}
    (h : a ∈ tree ω b) : tree ω a = tree ω b := by
  exact congrArg SimpleGraph.ConnectedComponent.supp h

theorem wiredAugmentedClass_eq_iff {d : ℕ} (ω : Configuration d) (a b : Lattice d) :
    wiredAugmentedClass ω a = wiredAugmentedClass ω b ↔
      tree ω a = tree ω b ∨ (ω ∈ percolatesAt a ∧ ω ∈ percolatesAt b) := by
  classical
  have heq (i j : Lattice d) (hfi : ω ∈ percolatesAt i) :
      infiniteSites ω = tree ω j → ω ∈ percolatesAt j := by
    intro h
    have hi : i ∈ infiniteSites ω := hfi
    rw [h] at hi
    have ht := tree_eq_of_mem ω hi
    change (tree ω i).Infinite at hfi
    rwa [ht] at hfi
  constructor
  · intro hab
    by_cases ha : ω ∈ percolatesAt a
    · right
      refine ⟨ha, ?_⟩
      by_contra hb
      exact hb (heq a b ha (by simpa [wiredAugmentedClass, ha, hb] using hab))
    · by_cases hb : ω ∈ percolatesAt b
      · exact False.elim (ha (heq b a hb (by simpa [wiredAugmentedClass, ha, hb] using hab.symm)))
      · exact Or.inl (by simpa [wiredAugmentedClass, ha, hb] using hab)
  · rintro (ht | ⟨ha, hb⟩)
    · by_cases ha : ω ∈ percolatesAt a
      · have hb : ω ∈ percolatesAt b := by simpa only [percolatesAt, Set.mem_setOf_eq, ht] using ha
        simp [wiredAugmentedClass, ha, hb]
      · have hb : ω ∉ percolatesAt b := by simpa only [percolatesAt, Set.mem_setOf_eq, ht] using ha
        simp [wiredAugmentedClass, ha, hb, ht]
    · simp [wiredAugmentedClass, ha, hb]

theorem measurableSet_distinctAugmented {d : ℕ} (S : Finset (Lattice d)) :
    MeasurableSet (distinctAugmented S) := by
  classical
  have eqMeas (a b : Lattice d) :
      MeasurableSet {ω : Configuration d | wiredAugmentedClass ω a = wiredAugmentedClass ω b} := by
    simp only [wiredAugmentedClass_eq_iff, tree_eq_iff_reachable, Set.setOf_or, Set.setOf_and]
    exact (measurableSet_reachable a b).union ((measurableSet_percolatesAt a).inter
      (measurableSet_percolatesAt b))
  have h : distinctAugmented S =
      ⋂ a : (↑S : Set (Lattice d)), ⋂ b : (↑S : Set (Lattice d)),
        {ω | wiredAugmentedClass ω a.val ≠ wiredAugmentedClass ω b.val ∨ a = b} := by
    ext ω
    simp only [distinctAugmented, Set.mem_setOf_eq, Set.mem_iInter, Set.InjOn, Subtype.forall,
      Subtype.mk.injEq]
    constructor
    · intro h a ha b hb
      by_cases heq : wiredAugmentedClass ω a = wiredAugmentedClass ω b
      · exact Or.inr (h ha hb heq)
      · exact Or.inl heq
    · intro h a ha b hb hab
      exact (h a ha b hb).resolve_left (not_not_intro hab)
  rw [h]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases hab : a = b
  · simp [hab]
  · simpa [hab, ← Set.compl_setOf] using (eqMeas a.val b.val).compl

theorem diffuseLocalProbability_zero {d : ℕ} (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ] (r : ℕ) (S : Finset (Lattice d)) :
    diffuseLocalProbability μ 0 r S = μ.real (distinctAugmented S) := by
  simp [diffuseLocalProbability, diffuseWeight]
  exact integral_indicator_one (measurableSet_distinctAugmented S)

theorem measurableSet_diffuseInfiniteClassEvent {d : ℕ} (S : Finset (Lattice d)) :
    MeasurableSet (diffuseInfiniteClassEvent S) := by
  classical
  have h : diffuseInfiniteClassEvent S =
      ⋃ i : (↑S : Set (Lattice d)), percolatesAt i ∩ separatedFinite (S.erase i) := by
    ext ω
    simp only [diffuseInfiniteClassEvent, Set.mem_setOf_eq, Set.mem_iUnion, Subtype.exists,
      Set.mem_inter_iff, Finset.mem_coe, exists_prop]
  rw [h]
  exact MeasurableSet.iUnion fun i => (measurableSet_percolatesAt i.val).inter
    (measurableSet_separatedFinite (S.erase i.val))

theorem measurable_wiredClass_mem {d : ℕ} (a b : Lattice d) :
    MeasurableSet {ω : Configuration d | b ∈ wiredAugmentedClass ω a} := by
  classical
  have h : {ω : Configuration d | b ∈ wiredAugmentedClass ω a} =
      (percolatesAt a ∩ percolatesAt b) ∪
      (percolatesAt a)ᶜ ∩ {ω | b ∈ tree ω a} := by
    ext ω
    by_cases ha : ω ∈ percolatesAt a <;>
      simp [wiredAugmentedClass, infiniteSites, ha]
  rw [h]
  exact ((measurableSet_percolatesAt a).inter (measurableSet_percolatesAt b)).union
    ((measurableSet_percolatesAt a).compl.inter (measurableSet_tree_mem a b))

private theorem measurableSet_augmentedSection_eq {d : ℕ} (B C : Finset (Lattice d))
    (a : Lattice d) :
    MeasurableSet {ω : Configuration d | augmentedSection B ω a = C} := by
  classical
  simp only [Finset.ext_iff, augmentedSection, Finset.mem_filter]
  refine (Measurable.forall (fun b : Lattice d => Measurable.iff
    (Measurable.and measurable_const (measurableSet_setOf.mp (measurable_wiredClass_mem a b)))
    measurable_const)).setOf

private theorem measurableSet_augmentedSection_image {d : ℕ} (B C : Finset (Lattice d)) :
    MeasurableSet {ω : Configuration d | C ∈ B.image (augmentedSection B ω)} := by
  classical
  have h : {ω : Configuration d | C ∈ B.image (augmentedSection B ω)} =
      ⋃ a : (↑B : Set (Lattice d)), {ω | augmentedSection B ω a.val = C} := by
    ext ω
    simp [Finset.mem_image]
  rw [h]
  exact MeasurableSet.iUnion fun a => measurableSet_augmentedSection_eq B C a.val

theorem measurable_diffuseWeight {d : ℕ} (m r : ℕ) :
    Measurable (diffuseWeight (d := d) m r) := by
  classical
  let B := diffuseCube d r
  let f := fun (C : Finset (Lattice d)) (ω : Configuration d) =>
    if C ∈ B.image (augmentedSection B ω) then
      1 + (m : ℝ) * ((C.card : ℝ) / B.card) else 1
  have hmeas : Measurable (fun ω => ∏ C ∈ B.powerset, f C ω) :=
    Finset.measurable_prod _ fun C _ =>
      Measurable.ite (measurableSet_augmentedSection_image B C) measurable_const measurable_const
  convert hmeas using 1
  funext ω
  have hsubset : B.image (augmentedSection B ω) ⊆ B.powerset := by
    intro C hC
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_powerset.mpr (Finset.filter_subset ..)
  rw [← Finset.prod_subset hsubset (fun C _ hC => by simp only [f, if_neg hC])]
  refine Finset.prod_congr rfl fun C hC => ?_
  simp only [f, if_pos hC]
  rfl

theorem diffuseWeight_nonneg {d : ℕ} (m r : ℕ) (ω : Configuration d) :
    1 ≤ diffuseWeight m r ω := by
  unfold diffuseWeight
  classical
  let B := diffuseCube d r
  change 1 ≤ ∏ C ∈ B.image (augmentedSection B ω), (1 + (m : ℝ) * ((C.card : ℝ) / B.card))
  calc
    1 = ∏ _C ∈ B.image (augmentedSection B ω), (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
      (fun _ _ => le_add_of_nonneg_right (by positivity))

theorem mem_own_wiredAugmentedClass {d : ℕ} (ω : Configuration d) (a : Lattice d) :
    a ∈ wiredAugmentedClass ω a := by
  classical
  by_cases ha : ω ∈ percolatesAt a
  · simp [wiredAugmentedClass, ha, infiniteSites]
  · simp only [wiredAugmentedClass, ha, if_false]
    rfl

theorem mem_wiredAugmentedClass_iff {d : ℕ} (ω : Configuration d) (a b : Lattice d) :
    a ∈ wiredAugmentedClass ω b ↔ wiredAugmentedClass ω a = wiredAugmentedClass ω b := by
  classical
  constructor
  · intro h
    by_cases hb : ω ∈ percolatesAt b
    · have ha : ω ∈ percolatesAt a := by
        simpa only [wiredAugmentedClass, hb, if_pos, infiniteSites, Set.mem_setOf_eq] using h
      exact (wiredAugmentedClass_eq_iff ω a b).mpr (Or.inr ⟨ha, hb⟩)
    · have htree : a ∈ tree ω b := by simpa only [wiredAugmentedClass, hb, if_false] using h
      have ht : tree ω a = tree ω b := congrArg SimpleGraph.ConnectedComponent.supp htree
      exact (wiredAugmentedClass_eq_iff ω a b).mpr (Or.inl ht)
  · intro h
    rw [← h]
    exact mem_own_wiredAugmentedClass ω a

theorem augmentedSection_eq_iff_of_mem {d : ℕ} (ω : Configuration d)
    (B : Finset (Lattice d)) {a b : Lattice d} (ha : a ∈ B) :
    augmentedSection B ω a = augmentedSection B ω b ↔
    wiredAugmentedClass ω a = wiredAugmentedClass ω b := by
  classical
  constructor
  · intro h
    have hm : a ∈ augmentedSection B ω a := by
      exact Finset.mem_filter.mpr ⟨ha, mem_own_wiredAugmentedClass ω a⟩
    rw [h] at hm
    exact (mem_wiredAugmentedClass_iff ω a b).mp (Finset.mem_filter.mp hm).2
  · intro h
    simp only [augmentedSection, h]

theorem sum_augmentedSection_cards {d : ℕ} (ω : Configuration d) (B : Finset (Lattice d)) :
    (∑ C ∈ B.image (augmentedSection B ω), C.card) = B.card := by
  classical
  rw [Finset.card_eq_sum_card_image (augmentedSection B ω) B]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
  congr 1
  ext b
  simp only [Finset.mem_filter]
  constructor
  · intro hb
    obtain ⟨hm, hw⟩ := Finset.mem_filter.mp hb
    exact ⟨hm, (augmentedSection_eq_iff_of_mem ω B hm).mpr ((mem_wiredAugmentedClass_iff ω b a).mp hw)⟩
  · intro hb
    exact Finset.mem_filter.mpr ⟨hb.1, (mem_wiredAugmentedClass_iff ω b a).mpr
      ((augmentedSection_eq_iff_of_mem ω B hb.1).mp hb.2)⟩

theorem diffuseWeight_le_exp {d : ℕ} (m r : ℕ) (ω : Configuration d) :
    diffuseWeight m r ω ≤ Real.exp (m : ℝ) := by
  classical
  let B := diffuseCube d r
  let parts := B.image (augmentedSection B ω)
  have hpos : 0 < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_diffuseCube d r⟩
  have hp : (∑ C ∈ parts, (m : ℝ) * ((C.card : ℝ) / B.card)) = (m : ℝ) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, sum_augmentedSection_cards ω B,
      div_self hpos.ne', mul_one]
  change (∏ C ∈ parts, (1 + (m : ℝ) * ((C.card : ℝ) / B.card))) ≤ _
  calc
    _ ≤ ∏ C ∈ parts, Real.exp ((m : ℝ) * ((C.card : ℝ) / B.card)) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun C _ => by
        simpa only [add_comm] using Real.add_one_le_exp ((m : ℝ) * ((C.card : ℝ) / B.card)))
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_sum, hp]

theorem integrable_diffuseWeight {d : ℕ} (μ : Measure (Configuration d))
    [IsFiniteMeasure μ] (m r : ℕ) : Integrable (diffuseWeight m r) μ := by
  apply (integrable_const (Real.exp (m : ℝ))).mono'
    (measurable_diffuseWeight m r).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (diffuseWeight_nonneg m r ω))]
    exact diffuseWeight_le_exp m r ω

theorem diffuseNormalization_one_le {d : ℕ} (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ] (m r : ℕ) :
    1 ≤ ∫ ω, diffuseWeight m r ω ∂μ := by
  have h := integral_mono (μ := μ) (f := fun _ => (1 : ℝ)) (g := diffuseWeight m r)
    (integrable_const 1) (integrable_diffuseWeight μ m r) (diffuseWeight_nonneg m r)
  simpa using h

private theorem measurable_augmentedSection_card {d : ℕ} (B : Finset (Lattice d))
    (a : Lattice d) :
    Measurable (fun ω : Configuration d => ((augmentedSection B ω a).card : ℝ)) := by
  classical
  have heq : (fun ω : Configuration d => ((augmentedSection B ω a).card : ℝ)) =
      fun ω => ∑ b ∈ B, if b ∈ wiredAugmentedClass ω a then 1 else 0 := by
    funext ω
    simp only [augmentedSection, Finset.sum_boole]
  rw [heq]
  exact Finset.measurable_sum _ (fun b _ =>
    Measurable.ite (measurable_wiredClass_mem a b) measurable_const measurable_const)

theorem diffuseLocalProbability_mem_Icc {d : ℕ} (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ] (m r : ℕ) (S : Finset (Lattice d)) :
    diffuseLocalProbability μ m r S ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let B := diffuseCube d r
  let u := fun (ω : Configuration d) => ∏ i ∈ S,
    (1 + (m : ℝ) * (((augmentedSection B ω i).card : ℝ) / B.card))⁻¹
  let f := (distinctAugmented S).indicator (fun ω => diffuseWeight m r ω * u ω)
  have huMeas : Measurable u := Finset.measurable_prod _ (fun i _ =>
    (measurable_const.add (measurable_const.mul
      ((measurable_augmentedSection_card B i).div_const (B.card : ℝ)))).inv)
  have hu (ω : Configuration d) : 0 ≤ u ω ∧ u ω ≤ 1 := by
    have hfactor (i : Lattice d) :
        1 ≤ 1 + (m : ℝ) * (((augmentedSection B ω i).card : ℝ) / B.card) :=
      le_add_of_nonneg_right (by positivity)
    refine ⟨Finset.prod_nonneg (fun i _ => by positivity), ?_⟩
    calc
      _ ≤ ∏ _i ∈ S, (1 : ℝ) := Finset.prod_le_prod
        (fun i _ => by positivity)
        (fun i _ => inv_le_one_of_one_le₀ (hfactor i))
      _ = _ := by simp
  have hf (ω : Configuration d) : 0 ≤ f ω ∧ f ω ≤ diffuseWeight m r ω := by
    have hw := zero_le_one.trans (diffuseWeight_nonneg m r ω)
    by_cases hω : ω ∈ distinctAugmented S
    · dsimp [f]
      rw [Set.indicator_of_mem hω]
      exact ⟨mul_nonneg hw (hu ω).1, mul_le_of_le_one_right hw (hu ω).2⟩
    · dsimp [f]
      rw [Set.indicator_of_not_mem hω]
      exact ⟨le_rfl, hw⟩
  have hfmeas : Measurable f :=
    ((measurable_diffuseWeight m r).mul huMeas).indicator (measurableSet_distinctAugmented S)
  have hfint : Integrable f μ := (integrable_diffuseWeight μ m r).mono'
    hfmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf ω).1]
      exact (hf ω).2))
  have hWpos := zero_lt_one.trans_le (diffuseNormalization_one_le μ m r)
  change (∫ ω, f ω ∂μ) / (∫ ω, diffuseWeight m r ω ∂μ) ∈ Set.Icc (0 : ℝ) 1
  exact ⟨div_nonneg (integral_nonneg (fun ω => (hf ω).1)) hWpos.le,
    (div_le_one hWpos).mpr (integral_mono hfint (integrable_diffuseWeight μ m r)
      (fun ω => (hf ω).2))⟩

theorem distinctAugmented_eq_union {d : ℕ} (S : Finset (Lattice d)) :
    distinctAugmented S = separatedFinite S ∪ diffuseInfiniteClassEvent S := by
  classical
  ext ω
  constructor
  · intro h
    have hd : (↑S : Set (Lattice d)).InjOn (wiredAugmentedClass ω) := h
    by_cases hi : ∃ a ∈ S, ω ∈ percolatesAt a
    · obtain ⟨a, ha, hia⟩ := hi
      right
      refine ⟨a, ha, hia, ?_⟩
      change (∀ i ∈ S.erase a, (tree ω i).Finite) ∧
        (↑(S.erase a) : Set (Lattice d)).InjOn (tree ω)
      constructor
      · intro i hi
        obtain ⟨hin, him⟩ := Finset.mem_erase.mp hi
        by_contra hf
        exact hin ((hd him ha) ((wiredAugmentedClass_eq_iff ω i a).2 (Or.inr ⟨hf, hia⟩)))
      · intro i hi j hj hij
        exact (hd (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj))
          ((wiredAugmentedClass_eq_iff ω i j).2 (Or.inl hij))
    · left
      change (∀ i ∈ S, (tree ω i).Finite) ∧ (↑S : Set (Lattice d)).InjOn (tree ω)
      refine ⟨fun i him => not_not.mp (fun h => hi ⟨i, him, h⟩), ?_⟩
      intro i him j hjm hij
      exact (hd him hjm) ((wiredAugmentedClass_eq_iff ω i j).2 (Or.inl hij))
  · rintro (h | ⟨a, ha, hp, hf⟩)
    · intro i hi j hj hij
      rcases (wiredAugmentedClass_eq_iff ω i j).1 hij with hij | ⟨hiInf, _⟩
      · exact h.2 hi hj hij
      · exact False.elim (hiInf (h.1 i hi))
    · intro i hi j hj hij
      by_cases hi' : i = a
      · subst i
        by_contra hne
        have hjf : (tree ω j).Finite := hf.1 j (Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩)
        rcases (wiredAugmentedClass_eq_iff ω a j).1 hij with hij | ⟨_, hjInf⟩
        · exact hp (hij ▸ hjf)
        · exact hjInf hjf
      · have hif : (tree ω i).Finite := hf.1 i (Finset.mem_erase.mpr ⟨hi', hi⟩)
        rcases (wiredAugmentedClass_eq_iff ω i j).1 hij with hij | ⟨hiInf, _⟩
        · have hjf : (tree ω j).Finite := hij ▸ hif
          have hj' : j ≠ a := fun h => hp (h ▸ hjf)
          exact hf.2 (Finset.mem_erase.mpr ⟨hi', hi⟩) (Finset.mem_erase.mpr ⟨hj', hj⟩) hij
        · exact False.elim (hiInf hif)

@[simp] theorem diffuseInfiniteClassEvent_singleton {d : ℕ} (a : Lattice d) :
    diffuseInfiniteClassEvent {a} = percolatesAt a := by
  classical
  ext ω
  simp only [diffuseInfiniteClassEvent, Set.mem_setOf_eq, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl, h, _⟩
    exact h
  · intro h
    refine ⟨a, rfl, h, ?_⟩
    have he : ({a} : Finset (Lattice d)).erase a = ∅ := Finset.erase_singleton a
    rw [he]
    simp [separatedFinite, Set.InjOn]

theorem diffuseInfiniteClassProbability_singleton {d : ℕ} (μ : Measure (Configuration d))
    (a : Lattice d) : diffuseInfiniteClassProbability μ {a} = μ.real (percolatesAt a) := by
  rw [diffuseInfiniteClassProbability, diffuseInfiniteClassEvent_singleton]

@[simp] theorem diffuseLocalProbability_empty {d : ℕ} (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ] (m r : ℕ) : diffuseLocalProbability μ m r ∅ = 1 := by
  have hW := zero_lt_one.trans_le (diffuseNormalization_one_le μ m r)
  have hEmpty : distinctAugmented (∅ : Finset (Lattice d)) = Set.univ := by
    ext ω
    simp [distinctAugmented, Set.InjOn]
  simp [diffuseLocalProbability, hEmpty, div_self hW.ne']

end ArborealGas
