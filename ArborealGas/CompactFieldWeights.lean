import ArborealGas.CountMeasurable
import ArborealGas.DiffuseResampling
import ArborealGas.ForcedMarkExpansion

/-! Transporting the compact field to a translated interior window. -/

namespace ArborealGas

open scoped BigOperators
attribute [local instance] Classical.decEq

/-- The diffuse mass at the sites of the translated compact support. -/
noncomputable def compactSiteField {d : ℕ} (a : Lattice d) (m r : ℕ) (x : Lattice d) : ℝ :=
  if x ∈ (diffuseCube d r).image (fun i => a + i) then
    (m : ℝ) / (diffuseCube d r).card
  else 0

theorem compactSiteField_nonneg {d : ℕ} (a : Lattice d) (m r : ℕ) (x : Lattice d) :
    0 ≤ compactSiteField a m r x := by
  unfold compactSiteField
  split_ifs <;> positivity

private theorem translated_augmentedClass_eq_iff {d : ℕ} (a x y : Lattice d)
    (ω : Configuration d) :
    wiredAugmentedClass (translateConfiguration a ω) x =
        wiredAugmentedClass (translateConfiguration a ω) y ↔
      wiredAugmentedClass ω (a + x) = wiredAugmentedClass ω (a + y) := by
  have hc : ∀ z : Lattice d, (translateConfiguration a ω ∈ percolatesAt z) ↔
      ω ∈ percolatesAt (a + z) := by
    intro z
    change ω ∈ translateConfiguration a ⁻¹' percolatesAt z ↔ _
    rw [preimage_translate_percolatesAt, add_comm z a]
  let e : translateConfiguration a ω ≃g ω := SimpleGraph.Iso.comap (Equiv.addRight a) ω
  have hr : (translateConfiguration a ω).Reachable x y ↔ ω.Reachable (a + x) (a + y) := by
    have h := (SimpleGraph.Iso.reachable_iff (φ := e) (u := x) (v := y)).symm
    change (translateConfiguration a ω).Reachable x y ↔ ω.Reachable (x + a) (y + a) at h
    simpa only [add_comm x a, add_comm y a] using h
  rw [wiredAugmentedClass_eq_iff, wiredAugmentedClass_eq_iff,
    tree_eq_iff_reachable, tree_eq_iff_reachable, hr]
  exact or_congr Iff.rfl (and_congr (hc x) (hc y))

private theorem classPartition_eq_of_relation {A X Y : Type*}
    [DecidableEq A] [DecidableEq X] [DecidableEq Y]
    (V : Finset A) (f : A → X) (g : A → Y) (t : A → ℝ)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    weightedClassFieldWeight V f t = weightedClassFieldWeight V g t := by
  classical
  rw [← sum_distinct_weighted_marks_eq_weightedClassFieldWeight,
    ← sum_distinct_weighted_marks_eq_weightedClassFieldWeight]
  apply Finset.sum_congr rfl
  intro M _
  have he : (↑M : Set A).InjOn f ↔ (↑M : Set A).InjOn g := by
    exact ⟨fun hI _ hx _ hy hxy => hI hx hy ((h _ _).mpr hxy),
      fun hI _ hx _ hy hxy => hI hx hy ((h _ _).mp hxy)⟩
  simp only [he]

private theorem weightedClassFieldWeight_eq_support {A X : Type*}
    [DecidableEq A] [DecidableEq X] (V W : Finset A) (hWV : W ⊆ V)
    (cls : A → X) (t : A → ℝ) (ht : ∀ x ∈ V, x ∉ W → t x = 0) :
    weightedClassFieldWeight V cls t = weightedClassFieldWeight W cls t := by
  classical
  rw [← sum_distinct_weighted_marks_eq_weightedClassFieldWeight,
    ← sum_distinct_weighted_marks_eq_weightedClassFieldWeight]
  symm
  refine Finset.sum_subset (Finset.powerset_mono.mpr hWV) ?_
  intro M hM hMW
  by_cases h : (↑M : Set A).InjOn cls
  · rw [if_pos h]
    obtain ⟨x,hx,hxW⟩ := Finset.not_subset.mp (fun hSub => hMW (Finset.mem_powerset.mpr hSub))
    exact Finset.prod_eq_zero hx (ht x (Finset.mem_powerset.mp hM hx) hxW)
  · exact if_neg h

private theorem fieldWeight_image {A B X : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq X]
    (V : Finset A) (e : A ↪ B) (cls : B → X) (t : B → ℝ) :
    weightedClassFieldWeight (V.map e) cls t =
      weightedClassFieldWeight V (cls ∘ e) (t ∘ e) := by
  classical
  have hImage : (V.map e).image cls = V.image (cls ∘ e) := by
    simp [Finset.map_eq_image, Finset.image_image]
  unfold weightedClassFieldWeight
  rw [hImage]
  apply Finset.prod_congr rfl
  intro c _
  have hfilter : (V.map e).filter (fun x => cls x = c) = (V.filter (fun x => cls (e x) = c)).map e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map]
    exact ⟨fun ⟨⟨a,ha,he⟩,h⟩ => ⟨a,⟨ha, he.symm ▸ h⟩,he⟩,
      fun ⟨a,⟨ha,h⟩,he⟩ => ⟨⟨a,ha,he⟩,he ▸ h⟩⟩
  rw [hfilter, Finset.sum_map]
  rfl

/-- The product over wired classes is invariant under transporting the
field and configuration together, with zero field off the support. -/
theorem compactFieldWeight_eq_diffuseWeight {d : ℕ} (a : Lattice d) (m r : ℕ)
    (V : Finset (Lattice d))
    (hV : (diffuseCube d r).image (fun i => a + i) ⊆ V) (ω : Configuration d) :
    weightedClassFieldWeight V (wiredAugmentedClass ω) (compactSiteField a m r) =
      diffuseWeight m r (translateConfiguration a ω) := by
  classical
  let B := diffuseCube d r
  let e : Lattice d ↪ Lattice d := (Equiv.addLeft a).toEmbedding
  let F := compactSiteField a m r
  let ζ := translateConfiguration a ω
  let c := (m : ℝ) / B.card
  have he (i : Lattice d) (hi : i ∈ B) : F (e i) = c := by
    unfold F compactSiteField
    have he' : e i ∈ (diffuseCube d r).image (fun j => a + j) :=
      Finset.mem_image.mpr ⟨i,hi,rfl⟩
    rw [if_pos he']
  have htOn :
      weightedClassFieldWeight B (wiredAugmentedClass ω ∘ e) (F ∘ e) =
        weightedClassFieldWeight B (wiredAugmentedClass ω ∘ e) (fun _ => c) := by
    rw [← sum_distinct_weighted_marks_eq_weightedClassFieldWeight,
      ← sum_distinct_weighted_marks_eq_weightedClassFieldWeight]
    apply Finset.sum_congr rfl
    intro M hM
    split_ifs
    · exact Finset.prod_congr rfl (fun i hi => he i (Finset.mem_powerset.mp hM hi))
    · rfl
  have hEq :
      weightedClassFieldWeight B (wiredAugmentedClass ζ) (fun _ => c) =
        weightedClassFieldWeight B (augmentedSection B ζ) (fun _ => c) := by
    rw [← sum_distinct_weighted_marks_eq_weightedClassFieldWeight,
      ← sum_distinct_weighted_marks_eq_weightedClassFieldWeight]
    apply Finset.sum_congr rfl
    intro M hM
    have h := Finset.mem_powerset.mp hM
    have hI : (↑M : Set (Lattice d)).InjOn (wiredAugmentedClass ζ) ↔
        (↑M : Set (Lattice d)).InjOn (augmentedSection B ζ) := by
      exact ⟨fun inj _ hi _ hj eq => inj hi hj
          ((augmentedSection_eq_iff_of_mem ζ B (h hi)).mp eq),
        fun inj _ hi _ hj eq => inj hi hj
          ((augmentedSection_eq_iff_of_mem ζ B (h hi)).mpr eq)⟩
    simp only [hI]
  have hFactor : weightedClassFieldWeight B (augmentedSection B ζ) (fun _ => c) = diffuseWeight m r ζ := by
    unfold weightedClassFieldWeight diffuseWeight
    apply Finset.prod_congr rfl
    intro C hC
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hC
    have heq : B.filter (fun i => augmentedSection B ζ i = augmentedSection B ζ x) =
        augmentedSection B ζ x := by
      ext i
      change i ∈ B.filter (fun i => augmentedSection B ζ i = augmentedSection B ζ x) ↔
        i ∈ B.filter (fun i => i ∈ wiredAugmentedClass ζ x)
      simp only [Finset.mem_filter]
      exact and_congr_right (fun hi => (augmentedSection_eq_iff_of_mem ζ B hi).trans
        (mem_wiredAugmentedClass_iff ζ i x).symm)
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    dsimp [c]
    ring
  calc
    _ = weightedClassFieldWeight (B.map e) (wiredAugmentedClass ω) F :=
      weightedClassFieldWeight_eq_support V _ (by simpa [B,e,Finset.map_eq_image] using hV)
        _ _ (by intro i _ hi; exact if_neg (by simpa [B,e,Finset.map_eq_image] using hi))
    _ = _ := (fieldWeight_image B e _ _).trans (htOn.trans
      ((classPartition_eq_of_relation B _ _ _ fun x y =>
        (translated_augmentedClass_eq_iff a x y ω).symm).trans (hEq.trans hFactor)))

theorem compactFieldClassGain_eq {d : ℕ} (a x : Lattice d) (m r : ℕ)
    (V : Finset (Lattice d)) (hV : (diffuseCube d r).image (fun i => a + i) ⊆ V)
    (ω : Configuration d) :
    (∑ u ∈ V.filter (fun u => wiredAugmentedClass ω u = wiredAugmentedClass ω (a + x)),
        compactSiteField a m r u) =
      (m : ℝ) * (((augmentedSection (diffuseCube d r) (translateConfiguration a ω) x).card : ℝ) /
        (diffuseCube d r).card) := by
  classical
  let B := diffuseCube d r
  let e : Lattice d ↪ Lattice d := (Equiv.addLeft a).toEmbedding
  let p (u : Lattice d) := wiredAugmentedClass ω u = wiredAugmentedClass ω (a + x)
  let C := augmentedSection B (translateConfiguration a ω) x
  let F := compactSiteField a m r
  have hMap : (B.map e).filter p = C.map e := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_map, C, augmentedSection]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,hp⟩
      exact ⟨v,⟨hv,(mem_wiredAugmentedClass_iff _ _ _).mpr
          ((translated_augmentedClass_eq_iff a v x ω).mpr hp)⟩,rfl⟩
    · rintro ⟨v,⟨hv,hc⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,(translated_augmentedClass_eq_iff a v x ω).mp
        ((mem_wiredAugmentedClass_iff _ _ _).mp hc)⟩
  have hsub : (B.map e).filter p ⊆ V.filter p := by
    apply Finset.filter_subset_filter
    simpa [B,e,Finset.map_eq_image] using hV
  have hsum : (∑ u ∈ (B.map e).filter p, F u) = ∑ u ∈ V.filter p, F u := by
    refine Finset.sum_subset hsub (fun u hu hnot => ?_)
    apply if_neg
    intro huB
    exact hnot (Finset.mem_filter.mpr
      ⟨by simpa only [B,e,Finset.map_eq_image] using huB, (Finset.mem_filter.mp hu).2⟩)
  change (∑ u ∈ V.filter p, F u) = (m : ℝ) * ((C.card : ℝ) / B.card)
  rw [← hsum, hMap, Finset.sum_map]
  calc
    _ = ∑ _v ∈ C, (m : ℝ) / B.card := by
      apply Finset.sum_congr rfl
      intro v hv
      have hvB := (Finset.mem_filter.mp hv).1
      unfold F compactSiteField
      exact if_pos (Finset.mem_image.mpr ⟨v,hvB,rfl⟩)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The compact-field numerator in the wired quotient agrees with the
diffuse pattern weight after translation. -/
theorem compactFieldPatternWeight_eq_diffusePatternWeight {d : ℕ}
    (a : Lattice d) (m r : ℕ) (V S : Finset (Lattice d))
    (hV : (diffuseCube d r).image (fun i => a + i) ⊆ V)
    (hS : S.image (fun i => a + i) ⊆ V) (ω : Configuration d) :
    (if (↑(S.image (fun i => a + i)) : Set (Lattice d)).InjOn (wiredAugmentedClass ω) then
      weightedClassFieldWeight (remainingMarkSites V (S.image (fun i => a + i)) (wiredAugmentedClass ω))
        (wiredAugmentedClass ω) (compactSiteField a m r) else 0) =
      diffusePatternWeight m r S (translateConfiguration a ω) := by
  classical
  let T := S.image (fun i => a + i)
  let ζ := translateConfiguration a ω
  have hI : (↑T : Set (Lattice d)).InjOn (wiredAugmentedClass ω) ↔ ζ ∈ distinctAugmented S := by
    constructor
    · intro hi x hx y hy hxy
      exact add_left_cancel (hi (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
        ((translated_augmentedClass_eq_iff a x y ω).mp hxy))
    · intro hi x hx y hy hxy
      obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
      exact congrArg (a + ·) (hi hx' hy' ((translated_augmentedClass_eq_iff a x' y' ω).mpr hxy))
  change (if (↑T : Set (Lattice d)).InjOn (wiredAugmentedClass ω) then
    weightedClassFieldWeight (remainingMarkSites V T (wiredAugmentedClass ω))
      (wiredAugmentedClass ω) (compactSiteField a m r) else 0) = diffusePatternWeight m r S ζ
  by_cases hc : ζ ∈ distinctAugmented S
  · rw [if_pos (hI.mpr hc), weightedClassFieldWeight_remaining_eq V T hS _ _
      (fun u _ => compactSiteField_nonneg a m r u) (hI.mpr hc),
    compactFieldWeight_eq_diffuseWeight a m r V hV, diffusePatternWeight, Set.indicator_of_mem hc]
    congr 1
    rw [show T = S.map (Equiv.addLeft a).toEmbedding by simp [T,Finset.map_eq_image], Finset.prod_map]
    exact Finset.prod_congr rfl (fun x _ => by
      change (1 + ∑ u ∈ V.filter (fun u => wiredAugmentedClass ω u = wiredAugmentedClass ω (a + x)),
          compactSiteField a m r u)⁻¹ = _
      rw [compactFieldClassGain_eq a x m r V hV])
  · rw [if_neg (fun hu => hc (hI.mp hu)), diffusePatternWeight, Set.indicator_of_not_mem hc]

end ArborealGas
