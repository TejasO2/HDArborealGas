import ArborealGas.DiffuseField
import ArborealGas.Density
import ArborealGas.CountMeasurable
import ArborealGas.LatticePressure

/-!
# The fixed-mass diffuse limit

The spatial ergodic theorem supplies convergence of the fraction of sites in
infinite trees. The lemma `infiniteSiteFraction_eq_spatialAverage` identifies
this fraction with the orbit average of the indicator that the origin lies in
an infinite tree.

At fixed total field mass, each finite class contributes a factor depending on
its volume fraction. Averaging over sites bounds the sum of the squares of
these fractions by the expectation of a truncated root-tree size divided by
the cube volume. Stationarity and dominated convergence make this bound vanish.
The logarithmic estimate in `Density` then gives convergence of the tilt in
mean to a positive constant.

For any fixed set of designated sites, the unmarked probability of a finite
class tends to one. On the distinct-class event at most one designated site
belongs to the wired infinite class. Its unmarked probability tends to the
reciprocal of one plus the total mass times the infinite-site density. Taking
the ratio of the weighted expectation and the normalizing constant gives the
fixed-mass limit.
-/

namespace ArborealGas

open Filter MeasureTheory

attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology

/-- The volume fraction of the infinite augmented class. -/
noncomputable def infiniteSiteFraction {d : ℕ} (r : ℕ) (ω : Configuration d) : ℝ := by
  classical
  let B := diffuseCube d r
  exact ((B.filter fun i => ω ∈ percolatesAt i).card : ℝ) / B.card

/-- The infinite-site fraction is the spatial average of the origin event. -/
theorem infiniteSiteFraction_eq_spatialAverage {d : ℕ} (r : ℕ) (ω : Configuration d) :
    infiniteSiteFraction r ω =
      (∑ a ∈ diffuseCube d r,
        (percolatesAt (0 : Lattice d)).indicator (fun _ => (1 : ℝ))
          (translateConfiguration a ω)) / (diffuseCube d r).card := by
  classical
  unfold infiniteSiteFraction
  dsimp only
  rw [Finset.natCast_card_filter]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : translateConfiguration a ω ∈ percolatesAt (0 : Lattice d) ↔
      ω ∈ percolatesAt a := by
    change ω ∈ translateConfiguration a ⁻¹' percolatesAt (0 : Lattice d) ↔
      ω ∈ percolatesAt a
    rw [preimage_translate_percolatesAt, zero_add]
  simp only [Set.indicator_apply, he]

private theorem cube_card_pos (d r : ℕ) : (0 : ℝ) < (diffuseCube d r).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_diffuseCube d r⟩

private theorem cube_card_tendsto_atTop {d : ℕ} (hd : 0 < d) :
    Tendsto (fun r => ((diffuseCube d r).card : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun r => ?_) tendsto_natCast_atTop_atTop
  rw [card_diffuseCube]
  exact_mod_cast (show r ≤ (2*r+1)^d by
    calc
      r ≤ 2*r+1 := by omega
      _ ≤ (2*r+1)^d := Nat.le_pow hd)

private theorem measurable_infiniteSiteFraction {d : ℕ} (r : ℕ) :
    Measurable (fun ω : Configuration d => infiniteSiteFraction r ω) := by
  classical
  have heq : (fun ω : Configuration d => infiniteSiteFraction r ω) =
      fun ω => (∑ i ∈ diffuseCube d r, if ω ∈ percolatesAt i then (1 : ℝ) else 0) /
        (diffuseCube d r).card := by
    funext ω
    simp only [infiniteSiteFraction, Finset.sum_boole]
  rw [heq]
  exact (Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_percolatesAt i) measurable_const measurable_const).div_const _

private theorem infiniteSiteFraction_mem_Icc {d : ℕ} (r : ℕ) (ω : Configuration d) :
    infiniteSiteFraction r ω ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨by unfold infiniteSiteFraction; positivity, ?_⟩
  unfold infiniteSiteFraction
  exact (div_le_one (cube_card_pos d r)).mpr (by exact_mod_cast Finset.card_filter_le ..)

private noncomputable def finiteSectionFraction {d : ℕ} (B : Finset (Lattice d))
    (ω : Configuration d) (i : Lattice d) : ℝ := by
  classical
  exact if ω ∈ percolatesAt i then 0 else ((augmentedSection B ω i).card : ℝ) / B.card

private theorem measurable_section_card {d : ℕ} (B : Finset (Lattice d)) (a : Lattice d) :
    Measurable (fun ω : Configuration d => ((augmentedSection B ω a).card : ℝ)) := by
  classical
  have heq : (fun ω : Configuration d => ((augmentedSection B ω a).card : ℝ)) =
      fun ω => ∑ b ∈ B, if b ∈ wiredAugmentedClass ω a then 1 else 0 := by
    funext ω
    simp only [augmentedSection, Finset.sum_boole]
  rw [heq]
  exact Finset.measurable_sum _ fun b _ =>
    Measurable.ite (measurable_wiredClass_mem a b) measurable_const measurable_const

private theorem measurable_finiteSectionFraction {d : ℕ} (B : Finset (Lattice d))
    (a : Lattice d) :
    Measurable (fun ω : Configuration d => finiteSectionFraction B ω a) := by
  classical
  unfold finiteSectionFraction
  exact Measurable.ite (measurableSet_percolatesAt a) measurable_const
    ((measurable_section_card B a).div_const _)

private theorem augmentedSection_subset {d : ℕ} (B : Finset (Lattice d))
    (ω : Configuration d) (a : Lattice d) : augmentedSection B ω a ⊆ B :=
  Finset.filter_subset _ _

private theorem finiteSectionFraction_mem_Icc {d : ℕ} (r : ℕ) (ω : Configuration d)
    (a : Lattice d) : finiteSectionFraction (diffuseCube d r) ω a ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold finiteSectionFraction
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨by positivity, (div_le_one (cube_card_pos d r)).mpr ?_⟩
    exact_mod_cast Finset.card_le_card (augmentedSection_subset _ _ _)

private theorem finiteSection_le_treeCard {d : ℕ} (B : Finset (Lattice d))
    (ω : Configuration d) (a : Lattice d) (ha : ω ∉ percolatesAt a) :
    (augmentedSection B ω a).card ≤ (tree ω a).ncard := by
  classical
  have hf : (tree ω a).Finite := by
    simpa [percolatesAt, Set.Infinite] using ha
  rw [← Set.ncard_coe_Finset]
  apply Set.ncard_le_ncard _ hf
  intro b hb
  exact (Finset.mem_filter.mp (show b ∈ augmentedSection B ω a from hb)).2 |> fun h =>
    by simpa [wiredAugmentedClass, ha] using h

private theorem finiteSectionFraction_tendsto {d : ℕ} (hd : 0 < d)
    (ω : Configuration d) (a : Lattice d) :
    Tendsto (fun r => finiteSectionFraction (diffuseCube d r) ω a) atTop (𝓝 0) := by
  classical
  by_cases ha : ω ∈ percolatesAt a
  · simpa only [finiteSectionFraction, if_pos ha] using tendsto_const_nhds
  have ht : Tendsto (fun r => ((tree ω a).ncard : ℝ) / (diffuseCube d r).card) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (cube_card_tendsto_atTop hd))
  refine squeeze_zero (fun r => (finiteSectionFraction_mem_Icc r ω a).1) (fun r => ?_) ht
  simp only [finiteSectionFraction, if_neg ha]
  exact div_le_div_of_nonneg_right (by exact_mod_cast finiteSection_le_treeCard _ _ _ ha)
    (cube_card_pos d r).le

private theorem translated_tree_ncard {d : ℕ} (i a : Lattice d) (ω : Configuration d) :
    (tree (translateConfiguration i ω) a).ncard = (tree ω (a+i)).ncard := by
  let e := Equiv.addRight i
  let iso : translateConfiguration i ω ≃g ω := SimpleGraph.Iso.comap e ω
  have h : tree (translateConfiguration i ω) a = e ⁻¹' tree ω (a+i) := by
    ext b
    change b ∈ tree (translateConfiguration i ω) a ↔ e b ∈ tree ω (e a)
    simp only [tree, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact (SimpleGraph.Iso.reachable_iff (φ := iso)).symm
  rw [h]
  exact Set.ncard_preimage_of_injective_subset_range e.injective
    (by rw [e.surjective.range_eq]; exact Set.subset_univ _)

private noncomputable def originCap {d : ℕ} (r : ℕ) (i : Lattice d)
    (ω : Configuration d) : ℝ :=
  min 1 (((tree ω i).ncard : ℝ) / (diffuseCube d r).card)

private theorem measurable_originCap {d : ℕ} (r : ℕ) (a : Lattice d) :
    Measurable (originCap r a) := by
  unfold originCap
  exact measurable_const.min (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (measurable_tree_ncard a)).div_const _)

private theorem originCap_mem_Icc {d : ℕ} (r : ℕ) (a : Lattice d)
    (ω : Configuration d) : originCap r a ω ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

private theorem finiteSectionFraction_le_originCap {d : ℕ} (r : ℕ) (ω : Configuration d)
    (a : Lattice d) : finiteSectionFraction (diffuseCube d r) ω a ≤ originCap r a ω := by
  classical
  apply le_min (finiteSectionFraction_mem_Icc r ω a).2
  by_cases ha : ω ∈ percolatesAt a
  · simp only [finiteSectionFraction, if_pos ha]
    positivity
  · simp only [finiteSectionFraction, if_neg ha]
    exact div_le_div_of_nonneg_right (by exact_mod_cast finiteSection_le_treeCard _ _ _ ha)
      (cube_card_pos d r).le

private theorem expected_originCap_tendsto {d : ℕ} (hd : 0 < d)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ] :
    Tendsto (fun r => ∫ ω, originCap r 0 ω ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero (α := Configuration d) (μ := μ) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (bound := fun _ => 1)
  · exact fun r => (measurable_originCap r 0).aestronglyMeasurable
  · exact integrable_const 1
  · intro r
    exact Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (originCap_mem_Icc r 0 ω).1] using
        (originCap_mem_Icc r 0 ω).2
  · filter_upwards with ω
    refine squeeze_zero (fun r => (originCap_mem_Icc r 0 ω).1) (fun r => min_le_right _ _) ?_
    simpa only [div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (cube_card_tendsto_atTop hd))

private theorem expected_originCap_invariant {d : ℕ} {μ : Measure (Configuration d)}
    (hstat : TranslationInvariantLaw μ) (r : ℕ) (a : Lattice d) :
    (∫ ω, originCap r a ω ∂μ) = (∫ ω, originCap r 0 ω ∂μ) := by
  have h (ω : Configuration d) : originCap r 0 (translateConfiguration a ω) =
      originCap r a ω := by
    simp only [originCap, translated_tree_ncard, zero_add]
  calc
    _ = ∫ ω, originCap r 0 (translateConfiguration a ω) ∂μ := by simp_rw [h]
    _ = ∫ ω, originCap r 0 ω ∂(μ.map (translateConfiguration a)) :=
      (integral_map (measurable_translateConfiguration a).aemeasurable
        (measurable_originCap r 0).aestronglyMeasurable).symm
    _ = _ := by rw [hstat a]

private noncomputable def finiteClassSquares {d : ℕ} (r : ℕ)
    (ω : Configuration d) : ℝ :=
  (∑ a ∈ diffuseCube d r, finiteSectionFraction (diffuseCube d r) ω a) /
    (diffuseCube d r).card

private theorem measurable_finiteClassSquares {d : ℕ} (r : ℕ) :
    Measurable (fun ω : Configuration d => finiteClassSquares r ω) :=
  (Finset.measurable_sum _ fun a _ => measurable_finiteSectionFraction _ a).div_const _

private theorem finiteClassSquares_mem_Icc {d : ℕ} (r : ℕ) (ω : Configuration d) :
    finiteClassSquares r ω ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun a _ => (finiteSectionFraction_mem_Icc r ω a).1)
      (cube_card_pos d r).le, (div_le_one (cube_card_pos d r)).mpr ?_⟩
  simpa using Finset.sum_le_sum (s := diffuseCube d r)
    (fun a _ => (finiteSectionFraction_mem_Icc r ω a).2)

private theorem integrable_of_mem_Icc_unit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f)
    (hb : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ := by
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hb ω).1] using (hb ω).2

/-- The expected sum of squared finite-class volume fractions vanishes.
This uses stationarity and bounded convergence of the contribution of the root. -/
private theorem expected_finiteClassSquares_tendsto {d : ℕ} (hd : 0 < d)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ]
    (hstat : TranslationInvariantLaw μ) :
    Tendsto (fun r => ∫ ω, finiteClassSquares r ω ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun r => integral_nonneg fun ω => (finiteClassSquares_mem_Icc r ω).1)
    (fun r => ?_) (expected_originCap_tendsto hd μ)
  let B := diffuseCube d r
  have hi (a : Lattice d) : Integrable (originCap r a) μ :=
    integrable_of_mem_Icc_unit (measurable_originCap r a) (originCap_mem_Icc r a)
  have hmajor : Integrable (fun ω => (∑ a ∈ B, originCap r a ω) / (B.card : ℝ)) μ :=
    (integrable_finset_sum _ fun a _ => hi a).div_const _
  calc
    _ ≤ ∫ ω, (∑ a ∈ B, originCap r a ω) / (B.card : ℝ) ∂μ :=
      integral_mono (integrable_of_mem_Icc_unit (measurable_finiteClassSquares r)
        (finiteClassSquares_mem_Icc r)) hmajor fun ω =>
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun a _ => finiteSectionFraction_le_originCap r ω a)
        (cube_card_pos d r).le
    _ = _ := by
      rw [integral_div, integral_finset_sum _ (fun a _ => hi a)]
      simp_rw [expected_originCap_invariant hstat r]
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (cube_card_pos d r).ne'

private noncomputable def infiniteSection {d : ℕ} (B : Finset (Lattice d))
    (ω : Configuration d) : Finset (Lattice d) := by
  classical
  exact B.filter fun i => ω ∈ percolatesAt i

private theorem section_eq_infiniteSection {d : ℕ} (B : Finset (Lattice d))
    (ω : Configuration d) {a : Lattice d} (ha : a ∈ B) :
    augmentedSection B ω a = infiniteSection B ω ↔ ω ∈ percolatesAt a := by
  classical
  constructor
  · intro h
    have hmem : a ∈ augmentedSection B ω a :=
      Finset.mem_filter.mpr ⟨ha, mem_own_wiredAugmentedClass ω a⟩
    rw [h] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro h
    simp only [augmentedSection, infiniteSection, wiredAugmentedClass, if_pos h,
      infiniteSites, Set.mem_setOf_eq]

private theorem section_fiber {d : ℕ} (B : Finset (Lattice d)) (ω : Configuration d)
    {C : Finset (Lattice d)} (hC : C ∈ B.image (augmentedSection B ω)) :
    B.filter (fun b => augmentedSection B ω b = C) = C := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
  ext b
  simp only [augmentedSection, Finset.mem_filter]
  constructor
  · rintro ⟨hb, h⟩
    have heq : augmentedSection B ω b = augmentedSection B ω a := h
    exact ⟨hb, (mem_wiredAugmentedClass_iff ω b a).mpr
      ((augmentedSection_eq_iff_of_mem ω B hb).mp heq)⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    exact (augmentedSection_eq_iff_of_mem ω B hb).mpr
      ((mem_wiredAugmentedClass_iff ω b a).mp h)

private theorem infiniteSection_eq_empty_of_not_mem {d : ℕ} (B : Finset (Lattice d))
    (ω : Configuration d)
    (h : infiniteSection B ω ∉ B.image (augmentedSection B ω)) :
    infiniteSection B ω = ∅ := by
  classical
  by_contra hh
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hh
  obtain ⟨ha, hinf⟩ := Finset.mem_filter.mp ha
  exact h (Finset.mem_image.mpr ⟨a, ha, (section_eq_infiniteSection B ω ha).mpr hinf⟩)

private theorem finiteClassSquares_eq_sum {d : ℕ} (r : ℕ) (ω : Configuration d) :
    let B := diffuseCube d r
    let F := (B.image (augmentedSection B ω)).erase (infiniteSection B ω)
    finiteClassSquares r ω = ∑ C ∈ F, (((C.card : ℝ) / B.card) ^ 2) := by
  classical
  dsimp only
  let B := diffuseCube d r
  let g := augmentedSection B ω
  let I := infiniteSection B ω
  let f (C : Finset (Lattice d)) : ℝ := if C = I then 0 else (C.card : ℝ) / B.card
  have hmap : ∀ a ∈ B, g a ∈ B.image g := fun a ha =>
    Finset.mem_image_of_mem g ha
  have hf (a : Lattice d) (ha : a ∈ B) :
      finiteSectionFraction B ω a = f (g a) := by
    simp only [f, g, I, section_eq_infiniteSection B ω ha, finiteSectionFraction]
  have hpos : 0 < (B.card : ℝ) := cube_card_pos d r
  calc
    finiteClassSquares r ω = (∑ a ∈ B, f (g a)) / B.card := by
      unfold finiteClassSquares
      rw [Finset.sum_congr rfl hf]
    _ = (∑ C ∈ B.image g, ∑ a ∈ B.filter (fun a => g a = C), f C) / B.card := by
      rw [Finset.sum_fiberwise_of_maps_to' hmap f]
    _ = (∑ C ∈ B.image g, (C.card : ℝ) * f C) / B.card := by
      congr 1
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [section_fiber B ω hC, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ C ∈ (B.image g).erase I, (((C.card : ℝ) / B.card)^2) := by
      rw [Finset.sum_div]
      calc
        _ = ∑ C ∈ B.image g, (if C ≠ I then (((C.card : ℝ) / B.card)^2) else 0) := by
          refine Finset.sum_congr rfl fun C _ => ?_
          by_cases h : C = I
          · simp [f, h]
          · simp only [f, if_neg h, if_pos h]
            ring
        _ = _ := by rw [← Finset.sum_filter, Finset.filter_ne']

private theorem diffuse_partition_identities {d : ℕ} (m r : ℕ) (ω : Configuration d) :
    let B := diffuseCube d r
    let F := (B.image (augmentedSection B ω)).erase (infiniteSection B ω)
    ((∑ C ∈ F, ((C.card : ℝ) / B.card)) = 1 - infiniteSiteFraction r ω) ∧
    diffuseWeight m r ω =
       (1 + (m : ℝ) * infiniteSiteFraction r ω) *
         ∏ C ∈ F, (1 + (m : ℝ) * ((C.card : ℝ) / B.card)) := by
  classical
  let B := diffuseCube d r
  let A := B.image (augmentedSection B ω)
  let I := infiniteSection B ω
  let f (C : Finset (Lattice d)) : ℝ := (C.card : ℝ) / B.card
  have hs : ∑ C ∈ A, f C = 1 := by
    unfold f
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_augmentedSection_cards,
      div_self (cube_card_pos d r).ne']
  change (∑ C ∈ A.erase I, f C) = 1 - f I ∧
    (∏ C ∈ A, (1 + (m : ℝ) * f C)) =
      (1 + (m : ℝ) * f I) * ∏ C ∈ A.erase I, (1 + (m : ℝ) * f C)
  by_cases hi : I ∈ A
  · constructor
    · have h := Finset.sum_erase_add A f hi
      linarith
    · exact (Finset.mul_prod_erase _ _ hi).symm
  · have hz : I = ∅ := infiniteSection_eq_empty_of_not_mem B ω hi
    have he : f I = 0 := by simp [f, hz]
    simp [he, Finset.erase_eq_of_not_mem hi, hs]

private noncomputable def weightBaseline (m : ℕ) (s : ℝ) : ℝ :=
  (1 + (m : ℝ) * s) * Real.exp ((m : ℝ) * (1 - s))

private theorem weightBaseline_pos (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 < weightBaseline m s := by
  unfold weightBaseline
  positivity

private theorem weightBaseline_le_exp (m : ℕ) (s : ℝ) :
    weightBaseline m s ≤ Real.exp (m : ℝ) := by
  unfold weightBaseline
  calc
    _ ≤ Real.exp ((m : ℝ) * s) * Real.exp ((m : ℝ) * (1 - s)) :=
      mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp ((m : ℝ) * s))
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem continuous_weightBaseline (m : ℕ) : Continuous (weightBaseline m) := by
  unfold weightBaseline
  fun_prop

private theorem diffuseWeight_error {d : ℕ} (m r : ℕ) (ω : Configuration d) :
    |diffuseWeight m r ω - weightBaseline m (infiniteSiteFraction r ω)| ≤
      (Real.exp (m : ℝ) * ((m : ℝ)^2 / 2)) * finiteClassSquares r ω := by
  classical
  let B := diffuseCube d r
  let F := (B.image (augmentedSection B ω)).erase (infiniteSection B ω)
  let s := infiniteSiteFraction r ω
  let W := diffuseWeight m r ω
  let Y := weightBaseline m s
  let ℓ := Real.log (1 + (m : ℝ) * s) + (m : ℝ) * (1 - s)
  have hs : 0 ≤ s := (infiniteSiteFraction_mem_Icc r ω).1
  have hbase : 0 < 1 + (m : ℝ) * s := by positivity
  have hW : 0 < W := (zero_lt_one.trans_le (diffuseWeight_nonneg m r ω))
  have hY : Y = Real.exp ℓ := by
    unfold Y weightBaseline ℓ
    rw [Real.exp_add, Real.exp_log hbase]
  have h := diffuse_partition_identities m r ω
  have hl := diffuseWeight_log_error F (fun C => ((C.card : ℝ) / B.card))
    s (m : ℝ) (Nat.cast_nonneg _) hs (fun C _ => by positivity) h.1
  have hErr : 0 ≤ ℓ - Real.log W ∧
      ℓ - Real.log W ≤ ((m : ℝ)^2 / 2) * finiteClassSquares r ω := by
    rw [finiteClassSquares_eq_sum]
    simpa only [B, F, s, W, ℓ, h.2] using hl
  have hWY : W ≤ Y := by
    rw [hY, ← Real.exp_log hW, Real.exp_le_exp]
    linarith [hErr.1]
  have hrel : 1 - Real.exp (Real.log W - ℓ) ≤ ℓ - Real.log W := by
    linarith [Real.add_one_le_exp (Real.log W - ℓ)]
  change |W - Y| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hWY), neg_sub]
  calc
    Y - W = Y * (1 - Real.exp (Real.log W - ℓ)) := by
      rw [hY, mul_sub, mul_one, ← Real.exp_add]
      rw [show ℓ + (Real.log W - ℓ) = Real.log W by ring, Real.exp_log hW]
    _ ≤ Y * (ℓ - Real.log W) :=
      mul_le_mul_of_nonneg_left hrel (weightBaseline_pos m hs).le
    _ ≤ Real.exp (m : ℝ) * (((m : ℝ)^2 / 2) * finiteClassSquares r ω) :=
      mul_le_mul (weightBaseline_le_exp m s) hErr.2 hErr.1 (Real.exp_pos _).le
    _ = _ := by ring

private theorem diffuseWeight_tendsto_in_mean {d : ℕ} (hd : 0 < d)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ]
    (hstat : TranslationInvariantLaw μ) {θ : ℝ}
    (hSpatial : ∀ᵐ ω ∂μ, Tendsto (fun r => infiniteSiteFraction r ω) atTop (𝓝 θ))
    (m : ℕ) :
    Tendsto (fun r => ∫ ω, |diffuseWeight m r ω - weightBaseline m θ| ∂μ) atTop (𝓝 0) := by
  let c := weightBaseline m θ
  let B := Real.exp (m : ℝ) * ((m : ℝ)^2/2)
  let Y (r : ℕ) (ω : Configuration d) := weightBaseline m (infiniteSiteFraction r ω)
  have hY (r : ℕ) : Measurable (Y r) :=
    (continuous_weightBaseline m).measurable.comp (measurable_infiniteSiteFraction r)
  have hYb (r : ℕ) (ω : Configuration d) : 0 ≤ Y r ω ∧ Y r ω ≤ Real.exp (m : ℝ) :=
    ⟨(weightBaseline_pos m (infiniteSiteFraction_mem_Icc r ω).1).le,
      weightBaseline_le_exp m (infiniteSiteFraction r ω)⟩
  have hYint (r : ℕ) : Integrable (Y r) μ := by
    apply (integrable_const (Real.exp (m : ℝ))).mono' (hY r).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hYb r ω).1] using (hYb r ω).2
  have hYlim : Tendsto (fun r => ∫ ω, |Y r ω - c| ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (α := Configuration d) (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (bound := fun _ => Real.exp (m : ℝ) + |c|)
    · exact fun r => ((hY r).sub measurable_const).abs.aestronglyMeasurable
    · exact integrable_const _
    · intro r
      refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_abs]
      have htriangle := abs_sub_le (Y r ω) 0 c
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (hYb r ω).1] at htriangle
      exact htriangle.trans (add_le_add_right (hYb r ω).2 _)
    · filter_upwards [hSpatial] with ω hw
      have hc : Tendsto (fun r => Y r ω) atTop (𝓝 c) :=
        ((continuous_weightBaseline m).continuousAt (x := θ)).tendsto.comp hw
      simpa only [sub_self, abs_zero] using (hc.sub (tendsto_const_nhds (x := c))).abs
  have hupper : Tendsto (fun r => B * (∫ ω, finiteClassSquares r ω ∂μ) +
      ∫ ω, |Y r ω - c| ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      ((expected_finiteClassSquares_tendsto hd μ hstat).const_mul B).add hYlim
  refine squeeze_zero (fun r => integral_nonneg fun ω => abs_nonneg _) (fun r => ?_) hupper
  have hSq := integrable_of_mem_Icc_unit (μ := μ) (measurable_finiteClassSquares r)
    (finiteClassSquares_mem_Icc r)
  calc
    _ ≤ ∫ ω, B * finiteClassSquares r ω + |Y r ω - c| ∂μ := by
      apply integral_mono ((integrable_diffuseWeight μ m r).sub (integrable_const c)).abs
        ((hSq.const_mul B).add ((hYint r).sub (integrable_const c)).abs)
      intro ω
      exact (abs_sub_le _ (Y r ω) _).trans
        (add_le_add_right (diffuseWeight_error m r ω) _)
    _ = _ := by
      have hf : Integrable (fun ω => B * finiteClassSquares r ω) μ := hSq.const_mul B
      have hg : Integrable (fun ω => |Y r ω - c|) μ :=
        ((hYint r).sub (integrable_const c)).abs
      rw [integral_add hf hg, integral_const_mul]

private noncomputable def offsetFactor {d : ℕ} (m r : ℕ)
    (ω : Configuration d) (a : Lattice d) : ℝ :=
  (1 + (m : ℝ) * (((augmentedSection (diffuseCube d r) ω a).card : ℝ) /
    (diffuseCube d r).card))⁻¹

private theorem offsetFactor_mem_Icc {d : ℕ} (m r : ℕ)
    (ω : Configuration d) (a : Lattice d) :
    offsetFactor m r ω a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold offsetFactor
  exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

private theorem measurable_offsetFactor {d : ℕ} (m r : ℕ) (a : Lattice d) :
    Measurable (fun ω : Configuration d => offsetFactor m r ω a) := by
  unfold offsetFactor
  exact (measurable_const.add (measurable_const.mul
    ((measurable_section_card (diffuseCube d r) a).div_const _))).inv

private theorem offsetFactor_tendsto {d : ℕ} (hd : 0 < d) (m : ℕ)
    (ω : Configuration d) (a : Lattice d) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : Tendsto (fun r => infiniteSiteFraction r ω) atTop (𝓝 θ)) :
    Tendsto (fun r => offsetFactor m r ω a) atTop
      (𝓝 (if ω ∈ percolatesAt a then (1 + (m : ℝ) * θ)⁻¹ else 1)) := by
  classical
  have hin (t : ℝ) (ht : 0 ≤ t) : (1 + (m : ℝ) * t) ≠ 0 := by positivity
  by_cases ha : ω ∈ percolatesAt a
  · simp only [offsetFactor, if_pos ha]
    have heq (r : ℕ) : augmentedSection (diffuseCube d r) ω a =
        infiniteSection (diffuseCube d r) ω := by
      simp only [augmentedSection, infiniteSection, wiredAugmentedClass, if_pos ha,
        infiniteSites, Set.mem_setOf_eq]
    simp_rw [heq]
    change Tendsto (fun r => (1 + (m : ℝ) * infiniteSiteFraction r ω)⁻¹)
      atTop (𝓝 ((1 + (m : ℝ) * θ)⁻¹))
    exact (tendsto_const_nhds.add (h.const_mul (m : ℝ))).inv₀ (hin θ hθ)
  · simp only [if_neg ha]
    have ht := finiteSectionFraction_tendsto hd ω a
    have hu := (tendsto_const_nhds.add (ht.const_mul (m : ℝ))).inv₀ (hin 0 le_rfl)
    simpa only [finiteSectionFraction, if_neg ha, mul_zero, add_zero, inv_one] using hu

private noncomputable def diffuseObservable {d : ℕ} (m r : ℕ)
    (S : Finset (Lattice d)) (ω : Configuration d) : ℝ :=
  (distinctAugmented S).indicator (fun ω => ∏ a ∈ S, offsetFactor m r ω a) ω

private theorem measurable_diffuseObservable {d : ℕ} (m r : ℕ)
    (S : Finset (Lattice d)) : Measurable (diffuseObservable m r S) :=
  (Finset.measurable_prod S fun a _ => measurable_offsetFactor m r a).indicator
    (measurableSet_distinctAugmented S)

private theorem diffuseObservable_mem_Icc {d : ℕ} (m r : ℕ)
    (S : Finset (Lattice d)) (ω : Configuration d) :
    diffuseObservable m r S ω ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold diffuseObservable
  by_cases h : ω ∈ distinctAugmented S
  · rw [Set.indicator_of_mem h]
    refine ⟨Finset.prod_nonneg (fun a _ => (offsetFactor_mem_Icc m r ω a).1), ?_⟩
    simpa using Finset.prod_le_prod (fun a _ => (offsetFactor_mem_Icc m r ω a).1)
      (fun a _ => (offsetFactor_mem_Icc m r ω a).2)
  · rw [Set.indicator_of_not_mem h]
    exact ⟨le_rfl, zero_le_one⟩

private noncomputable def limitingObservable {d : ℕ} (m : ℕ) (θ : ℝ)
    (S : Finset (Lattice d)) (ω : Configuration d) : ℝ :=
  (separatedFinite S).indicator (fun _ => 1) ω +
    (diffuseInfiniteClassEvent S).indicator (fun _ => (1 + (m : ℝ) * θ)⁻¹) ω

private theorem observable_pointwise_limit {d : ℕ} (hd : 0 < d)
    (m : ℕ) (S : Finset (Lattice d)) (ω : Configuration d) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : Tendsto (fun r => infiniteSiteFraction r ω) atTop (𝓝 θ)) :
    Tendsto (fun r => diffuseObservable m r S ω) atTop (𝓝 (limitingObservable m θ S ω)) := by
  classical
  let limFactor a := if ω ∈ percolatesAt a then (1 + (m : ℝ) * θ)⁻¹ else 1
  have hprod : Tendsto (fun r => ∏ a ∈ S, offsetFactor m r ω a) atTop (𝓝 (∏ a ∈ S, limFactor a)) :=
    tendsto_finset_prod _ fun a _ => offsetFactor_tendsto hd m ω a hθ h
  have hsep : ∀ i ∈ S, ω ∈ separatedFinite S → ω ∉ percolatesAt i :=
    fun i hi hS hinf => hinf (hS.1 i hi)
  have hdisj : ω ∈ separatedFinite S → ω ∉ diffuseInfiniteClassEvent S := by
    intro hS hI
    obtain ⟨a, ha, hina, _⟩ := hI
    exact hsep a ha hS hina
  by_cases hA : ω ∈ distinctAugmented S
  · have hCases : ω ∈ separatedFinite S ∨ ω ∈ diffuseInfiniteClassEvent S := by
      simpa only [distinctAugmented_eq_union, Set.mem_union] using hA
    simp only [diffuseObservable, Set.indicator_of_mem hA]
    rcases hCases with hS | hI
    · have hconst : (∏ a ∈ S, limFactor a) = 1 := by
        refine Finset.prod_eq_one fun a ha => ?_
        simp [limFactor, hsep a ha hS]
      simpa only [limitingObservable, Set.indicator_of_mem hS,
        Set.indicator_of_not_mem (hdisj hS), add_zero, hconst] using hprod
    · have hS : ω ∉ separatedFinite S := fun hs => hdisj hs hI
      have hI' := hI
      obtain ⟨a, ha, hia, hF⟩ := hI'
      have hrest : (∏ b ∈ S.erase a, limFactor b) = 1 := by
        refine Finset.prod_eq_one fun b hb => ?_
        have hbi : ω ∉ percolatesAt b := fun h => h (hF.1 b hb)
        simp [limFactor, hbi]
      have hconst : (∏ b ∈ S, limFactor b) = (1 + (m : ℝ) * θ)⁻¹ := by
        rw [← Finset.mul_prod_erase S limFactor ha, hrest, mul_one]
        simp [limFactor, hia]
      simpa only [limitingObservable, Set.indicator_of_mem hI,
        Set.indicator_of_not_mem hS, zero_add, hconst] using hprod
  · have hS : ω ∉ separatedFinite S := fun h => hA (by rw [distinctAugmented_eq_union]; exact Or.inl h)
    have hI : ω ∉ diffuseInfiniteClassEvent S := fun h =>
      hA (by rw [distinctAugmented_eq_union]; exact Or.inr h)
    simp only [diffuseObservable, Set.indicator_of_not_mem hA, limitingObservable,
      Set.indicator_of_not_mem hS, Set.indicator_of_not_mem hI, add_zero]
    exact tendsto_const_nhds

private theorem expected_limitingObservable {d : ℕ} (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ] (m : ℕ) (θ : ℝ) (S : Finset (Lattice d)) :
    (∫ ω, limitingObservable m θ S ω ∂μ) =
      δ μ S + diffuseInfiniteClassProbability μ S / (1 + (m : ℝ) * θ) := by
  unfold limitingObservable
  rw [integral_add ((integrable_const (1 : ℝ)).indicator (measurableSet_separatedFinite S))
    ((integrable_const ((1 + (m : ℝ)*θ)⁻¹)).indicator
      (measurableSet_diffuseInfiniteClassEvent S))]
  rw [integral_indicator_const _ (measurableSet_separatedFinite S),
    integral_indicator_const _ (measurableSet_diffuseInfiniteClassEvent S)]
  simp [δ, diffuseInfiniteClassProbability, div_eq_mul_inv, smul_eq_mul]

/-- The expected marked pattern at fixed diffuse mass has the specified limit.
The spatial ergodic theorem is needed only for the infinite-site fraction. -/
theorem diffuseRadiusLimit_of_spatialErgodic {d : ℕ} (hd : 0 < d)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ]
    (hstat : TranslationInvariantLaw μ)
    (hSpatial : ∀ᵐ ω ∂μ, Tendsto (fun r => infiniteSiteFraction r ω) atTop
      (𝓝 (μ.real (percolatesAt 0)))) (m : ℕ) (S : Finset (Lattice d)) :
    Tendsto (fun r => diffuseLocalProbability μ m r S) atTop
      (𝓝 (δ μ S + diffuseInfiniteClassProbability μ S /
        (1 + (m : ℝ) * (1 - δ μ {0})))) := by
  let θ := μ.real (percolatesAt (0 : Lattice d))
  have hθ : 0 ≤ θ := measureReal_nonneg
  let a := fun r ω => diffuseObservable m r S ω
  have ha (r : ℕ) : Measurable (a r) := measurable_diffuseObservable m r S
  have hab (r : ℕ) (ω : Configuration d) : a r ω ∈ Set.Icc (0 : ℝ) 1 :=
    diffuseObservable_mem_Icc m r S ω
  have hai (r : ℕ) : Integrable (a r) μ := integrable_of_mem_Icc_unit (ha r) (hab r)
  have haw (r : ℕ) : Integrable (fun ω => diffuseWeight m r ω * a r ω) μ := by
    apply (integrable_diffuseWeight μ m r).mono'
      (((measurable_diffuseWeight m r).mul (ha r)).aestronglyMeasurable)
    refine Filter.Eventually.of_forall fun ω => ?_
    have hn : 0 ≤ diffuseWeight m r ω := zero_le_one.trans (diffuseWeight_nonneg m r ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (hab r ω).1)]
    exact mul_le_of_le_one_right hn (hab r ω).2
  have hal : Tendsto (fun r => ∫ ω, a r ω ∂μ) atTop
      (𝓝 (δ μ S + diffuseInfiniteClassProbability μ S / (1 + (m : ℝ)*θ))) := by
    rw [← expected_limitingObservable μ m θ S]
    apply tendsto_integral_of_dominated_convergence (bound := fun _ => 1)
    · exact fun r => (ha r).aestronglyMeasurable
    · exact integrable_const 1
    · intro r
      exact Filter.Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hab r ω).1] using (hab r ω).2
    · exact hSpatial.mono fun ω h => observable_pointwise_limit hd m S ω hθ h
  have hAbs (r : ℕ) : ∀ᵐ ω ∂μ, |a r ω| ≤ 1 :=
    Filter.Eventually.of_forall fun ω => by simpa [abs_of_nonneg (hab r ω).1] using (hab r ω).2
  have hlim := tendsto_tiltedExpectation μ (fun r => diffuseWeight m r) a
    (weightBaseline m θ) _ (weightBaseline_pos m hθ) (integrable_diffuseWeight μ m)
    hai haw hAbs (diffuseWeight_tendsto_in_mean hd μ hstat hSpatial m) hal
  have heq (r : ℕ) :
      diffuseLocalProbability μ m r S =
        (∫ ω, diffuseWeight m r ω * a r ω ∂μ) / (∫ ω, diffuseWeight m r ω ∂μ) := by
    unfold diffuseLocalProbability
    dsimp only
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by
      classical
      by_cases hw : ω ∈ distinctAugmented S <;> simp [a, diffuseObservable, offsetFactor, hw]
  simp_rw [← heq] at hlim
  have hθeq : θ = 1 - δ μ {0} := by
    have he := density_identity μ (measurableSet_percolatesAt 0)
    dsimp [θ]
    linarith
  simpa only [hθeq] using hlim

/-- The epsilon-tail form used by the fixed-field comparison. -/
theorem diffuseRadiusApprox_of_spatialErgodic {d : ℕ} (hd : 0 < d)
    (μ : Measure (Configuration d)) [IsProbabilityMeasure μ]
    (hstat : TranslationInvariantLaw μ)
    (hSpatial : ∀ᵐ ω ∂μ, Tendsto (fun r => infiniteSiteFraction r ω) atTop
      (𝓝 (μ.real (percolatesAt 0)))) :
    ∀ m S ε, 0 < ε → ∃ R, ∀ r ≥ R,
      |diffuseLocalProbability μ m r S - (δ μ S +
        diffuseInfiniteClassProbability μ S / (1 + m * (1 - δ μ {0})))| < ε := by
  intro m S ε hε
  simpa only [Real.dist_eq] using
    (Metric.tendsto_atTop.mp (diffuseRadiusLimit_of_spatialErgodic hd μ hstat hSpatial m S) ε hε)

end ArborealGas
