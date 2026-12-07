import ArborealGas.WiredMarkProbability
import ArborealGas.BoundaryFiniteWeights
import ArborealGas.BoundaryGeometry
import ArborealGas.GhostFieldSqueeze

/-! # The field squeeze for the wired box -/

namespace ArborealGas

open SimpleGraph
open scoped BigOperators Sym2
attribute [local instance] Classical.propDecidable

private theorem boxObservation_contains_iff_quotientGhost {d m : ℕ} {W : Type*} [DecidableEq W]
    (cls : Lattice d → W) (E : Finset (Sym2 (Lattice d)))
    (hE : ∀ e ∈ E, ∀ a ∈ e, a ∈ boxSites d m)
    (U : Finset (BoxSite d m))
    (hU : ∀ a ∈ U, ∀ b : BoxSite d m, boxClassOfSite cls a = boxClassOfSite cls b → a = b)
    (A : Finset (BoxGhostLabel d)) (hA : A ⊆ boxGhostCandidates E m) :
    U ⊆ boxMarkObservation A ↔
      U.image (boxClassOfSite cls) ⊆ ghostMarks (labelledGraph (finiteBoxGhostEndpoint m cls) ↑A) := by
  classical
  have heq (a : BoxSite d m) (ha : a ∈ U) :
      a ∈ boxMarkObservation A ↔ boxClassOfSite cls a ∈
        ghostMarks (labelledGraph (finiteBoxGhostEndpoint m cls) ↑A) := by
    rw [mem_boxMarkObservation, mem_ghostMarks, adj_comm]
    change Sum.inr a.val ∈ A ↔ s(none, some (boxClassOfSite cls a)) ∈
      finiteBoxGhostEndpoint m cls '' (↑A : Set (BoxGhostLabel d)) ∧
      (none : Option (↥(boxQuotientClasses m cls))) ≠ some (boxClassOfSite cls a)
    constructor
    · intro hm
      exact ⟨⟨_, hm, (finiteBoxGhostEndpoint_eq_ghost_iff hE (hA hm) _).mpr ⟨a.val, rfl, rfl⟩⟩,
        by simp⟩
    · rintro ⟨⟨l, hl, he⟩, _⟩
      obtain ⟨b, hlb, hib⟩ := (finiteBoxGhostEndpoint_eq_ghost_iff hE (hA hl) _).mp he
      subst l
      let bs : BoxSite d m := ⟨b, (mark_mem_boxGhostCandidates b).mp (hA hl)⟩
      have hbs : a = bs := hU a ha bs (Subtype.ext hib.symm)
      simpa only [hbs] using hl
  constructor
  · intro h v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact (heq a ha).mp (h ha)
  · intro h a ha
    exact (heq a ha).mpr (h (Finset.mem_image_of_mem _ ha))

/-- The field at a quotient vertex is the sum of the original site
fields in its class. -/
noncomputable def wiredFiniteField {d : ℕ} (m : ℕ) {W : Type*} [DecidableEq W]
    (cls : Lattice d → W) (t : Lattice d → ℝ) (v : ↥(boxQuotientClasses m cls)) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : BoxSite d m => boxClassOfSite cls a = v), t a.val

private theorem effective_boxGhostWeight_real {d m : ℕ} {W : Type*} [DecidableEq W]
    (cls : Lattice d → W) (E : Finset (Sym2 (Lattice d)))
    (hE : ∀ e ∈ E, ∀ a ∈ e, a ∈ boxSites d m) (β : ℝ) (t : Lattice d → ℝ)
    (v : ↥(boxQuotientClasses m cls)) :
    parallelEdgeWeight (boxGhostCandidates E m) (finiteBoxGhostEndpoint m cls)
      (boxMarkEdgeWeight β t) s(none, some v) = wiredFiniteField m cls t v := by
  classical
  have h := finiteBoxGhostWeight_complex cls E hE (boxMarkEdgeWeight β t) (fun _ => 1) v
  have harg (l : BoxGhostLabel d) : boxLabelArgument (fun (_ : BoxSite d m) => (1 : ℂ)) l = 1 := by
    cases l <;> simp [boxLabelArgument]
  simp only [harg, mul_one, boxMarkEdgeWeight, Sum.elim_inr] at h
  unfold parallelEdgeWeight at h ⊢
  unfold wiredFiniteField
  apply Complex.ofReal_injective
  push_cast
  simpa only [boxMarkEdgeWeight] using h

private theorem weighted_boxLabelled_eq_finite_ghost {d m : ℕ} {W : Type*} [DecidableEq W]
    (cls : Lattice d → W) (E : Finset (Sym2 (Lattice d)))
    (hE : ∀ e ∈ E, ∀ a ∈ e, a ∈ boxSites d m) (β : ℝ) (t : Lattice d → ℝ)
    (f : SimpleGraph (Option (↥(boxQuotientClasses m cls))) → ℝ) :
    (∑ A ∈ (boxGhostCandidates E m).powerset,
      labelledProductWeight (fun A => labelledForest (boxGhostEndpoint cls) (↑A : Set _))
        (boxMarkEdgeWeight β t) A * f (labelledGraph (finiteBoxGhostEndpoint m cls) ↑A)) =
    ∑ G, ghostForestWeight (torusBulk (finiteBoxGhostHost m cls E))
      (finiteBoxBulkWeight m cls E (boxMarkEdgeWeight β t)) (wiredFiniteField m cls t) G * f G := by
  classical
  let C := boxGhostCandidates E m
  let p := finiteBoxGhostEndpoint m cls
  let w := boxMarkEdgeWeight β t
  calc
    _ = ∑ A ∈ C.powerset,
        if labelledForest p (↑A : Set _) then (∏ a ∈ A, w a) * f (labelledGraph p ↑A) else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      have h := finiteBoxGhostEndpoint_labelledForest_iff (cls := cls) hE (Finset.mem_powerset.mp hA)
      simp only [labelledProductWeight, ← h, p, w, ite_mul, zero_mul]
    _ = _ := by
      rw [sum_labelledForest_eq_sum_simpleGraphs C p w f]
      apply Finset.sum_congr rfl
      intro G _
      change (if G ≤ finiteBoxGhostHost m cls E ∧ G.IsAcyclic then _ else 0) = _
      rw [ghostForestWeight, le_finiteBoxGhostHost_iff cls E G]
      split_ifs
      · rw [prod_ghost_edgeFinset]
        simp only [p, w, C, finiteBoxBulkWeight, effective_boxGhostWeight_real cls E hE]
      · simp

theorem wiredFieldPartition_eq_finite_ghost {d m : ℕ} (ω : Configuration d)
    (β : ℝ) (t : Lattice d → ℝ) :
    let cls := wiredExteriorClass (boxEdges d m) ω
    let E := boxEdges d m
    wiredFieldPartition β (boxSites d m) E t ω =
      ghostPatternWeight (torusBulk (finiteBoxGhostHost m cls E))
        (finiteBoxBulkWeight m cls E (boxMarkEdgeWeight β t)) (wiredFiniteField m cls t) ∅ := by
  classical
  dsimp only
  let E := boxEdges d m
  let cls := wiredExteriorClass E ω
  have hE (e : Sym2 (Lattice d)) (he : e ∈ E) (a : Lattice d) (ha : a ∈ e) : a ∈ boxSites d m := by
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact (mem_boxEdges.mp he).1
      · exact (mem_boxEdges.mp he).2.1
  rw [← boxGhostPartition_eq_wiredFieldPartition, ghostPatternWeight_empty]
  simpa only [mul_one, hereditaryPartition, labelledProductWeight, E, cls] using
    (weighted_boxLabelled_eq_finite_ghost (m := m) cls E hE β t (fun _ => 1))

private theorem boxGhostMarkMass_contains_eq_finite_ghost {d m : ℕ} (ω : Configuration d)
    (β : ℝ) (t : Lattice d → ℝ) (U : Finset (BoxSite d m))
    (hU : ∀ a ∈ U, a.val ∈ boxInterior d m) (hω : IsLatticeForest ω) :
    let cls := wiredExteriorClass (boxEdges d m) ω
    let E := boxEdges d m
    let H := torusBulk (finiteBoxGhostHost m cls E)
    let w := finiteBoxBulkWeight m cls E (boxMarkEdgeWeight β t)
    let q := wiredFiniteField m cls t
    let S := U.image (boxClassOfSite cls)
    markEventWeight (boxGhostMarkMass m cls E (boxMarkEdgeWeight β t)) (fun A => U ⊆ A) =
      (∏ a ∈ S, q a) * ghostPatternProbability H w q S := by
  classical
  dsimp only
  let E := boxEdges d m
  let cls := wiredExteriorClass E ω
  let C := boxGhostCandidates E m
  let H := torusBulk (finiteBoxGhostHost m cls E)
  let w := finiteBoxBulkWeight m cls E (boxMarkEdgeWeight β t)
  let q := wiredFiniteField m cls t
  let S := U.image (boxClassOfSite cls)
  have hE (e : Sym2 (Lattice d)) (he : e ∈ E) (a : Lattice d) (ha : a ∈ e) : a ∈ boxSites d m := by
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact (mem_boxEdges.mp he).1
      · exact (mem_boxEdges.mp he).2.1
  have hsingle (a : BoxSite d m) (ha : a ∈ U) (b : BoxSite d m)
      (he : boxClassOfSite cls a = boxClassOfSite cls b) : a = b := by
    exact Subtype.ext ((wiredExteriorClass_eq_iff_of_mem_boxInterior hω (hU a ha)).mp
      (congrArg Subtype.val he))
  let f (G : SimpleGraph (Option (↥(boxQuotientClasses m cls)))) : ℝ :=
    if S ⊆ ghostMarks G then 1 else 0
  have hnum : finiteEventWeight C.powerset
      (labelledProductWeight (fun A => labelledForest (boxGhostEndpoint cls) (↑A : Set _))
        (boxMarkEdgeWeight β t)) ((fun A => U ⊆ A) ∘ boxMarkObservation) =
        ∑ G, if S ⊆ ghostMarks G then ghostForestWeight H w q G else 0 := by
    unfold finiteEventWeight
    rw [← ghostPatternWeight_mul_test_field, ghostPatternWeight_mul_test_field]
    trans ∑ A ∈ C.powerset,
        labelledProductWeight (fun A => labelledForest (boxGhostEndpoint cls) (↑A : Set _))
          (boxMarkEdgeWeight β t) A * f (labelledGraph (finiteBoxGhostEndpoint m cls) ↑A)
    · apply Finset.sum_congr rfl
      intro A hA
      have h := boxObservation_contains_iff_quotientGhost cls E hE U hsingle A (Finset.mem_powerset.mp hA)
      simp only [Function.comp_apply, h, f, S, mul_ite, mul_one, mul_zero]
    · have h := weighted_boxLabelled_eq_finite_ghost (m := m) cls E hE β t f
      rw [h]
      simp only [f, H, w, q, mul_ite, mul_one, mul_zero]
  unfold boxGhostMarkMass ghostPatternProbability
  rw [markEventWeight_weightedObservationMass, ← mul_div_assoc]
  change _ / (hereditaryPartition _ _ _) = _
  rw [boxGhostPartition_eq_wiredFieldPartition, wiredFieldPartition_eq_finite_ghost]
  rw [ghostPatternWeight_mul_test_field]
  congr 1

private theorem finiteBoxBulkWeight_independent_field {d m : ℕ} {W : Type*} [DecidableEq W]
    (cls : Lattice d → W) (E : Finset (Sym2 (Lattice d))) (β : ℝ) (t u : Lattice d → ℝ) :
    finiteBoxBulkWeight m cls E (boxMarkEdgeWeight β t) =
      finiteBoxBulkWeight m cls E (boxMarkEdgeWeight β u) := by
  classical
  funext e
  unfold finiteBoxBulkWeight parallelEdgeWeight
  apply Finset.sum_congr rfl
  intro l hl
  cases l with
  | inl l => rfl
  | inr a =>
    have ha := (mark_mem_boxGhostCandidates a).mp (Finset.mem_filter.mp hl).1
    have hc : cls a ∈ boxQuotientClasses m cls := Finset.mem_image_of_mem _ ha
    have he := (Finset.mem_filter.mp hl).2
    change s(restrictGhostVertex _ none, restrictGhostVertex _ (some (cls a))) = e.map some at he
    rw [restrictGhostVertex_none, restrictGhostVertex_some hc] at he
    induction e using Sym2.ind with
    | _ x y => simp [Sym2.eq_iff] at he

/-- Identify the wired box's field probability with the genuine finite
simple ghost law. At a test site the exterior fibre has one label.
Giving those test labels temporary unit weight avoids division by a
compact field that can vanish at a tested site. -/
theorem wiredFieldPattern_eq_finite_ghost {d m : ℕ} (ω : Configuration d)
    {β : ℝ} (hβ : 0 ≤ β) (t : Lattice d → ℝ) (ht : ∀ x, 0 ≤ t x)
    (U : Finset (BoxSite d m)) (hU : ∀ a ∈ U, a.val ∈ boxInterior d m) (hω : IsLatticeForest ω) :
    let E := boxEdges d m
    let cls := wiredExteriorClass E ω
    wiredFieldPattern β (boxSites d m) (U.image Subtype.val) E t ω =
      ghostPatternProbability (torusBulk (finiteBoxGhostHost m cls E))
        (finiteBoxBulkWeight m cls E (boxMarkEdgeWeight β (fun _ => 1)))
        (wiredFiniteField m cls t) (U.image (boxClassOfSite cls)) := by
  classical
  dsimp only
  let E := boxEdges d m
  let cls := wiredExteriorClass E ω
  let H := torusBulk (finiteBoxGhostHost m cls E)
  let w := finiteBoxBulkWeight m cls E (boxMarkEdgeWeight β (fun _ => 1))
  let T := U.image Subtype.val
  let S := U.image (boxClassOfSite cls)
  let t' (x : Lattice d) := if x ∈ T then 1 else t x
  let q := wiredFiniteField m cls t
  let q' := wiredFiniteField m cls t'
  have ht' (x : Lattice d) : 0 ≤ t' x := by by_cases hx : x ∈ T <;> simp [t', hx, ht]
  have hsingle (a : BoxSite d m) (ha : a ∈ U) (b : BoxSite d m)
      (he : boxClassOfSite cls a = boxClassOfSite cls b) : a = b := by
    exact Subtype.ext ((wiredExteriorClass_eq_iff_of_mem_boxInterior hω (hU a ha)).mp
      (congrArg Subtype.val he))
  have hone (a : BoxSite d m) (ha : a ∈ U) : t' a.val = 1 :=
    if_pos (Finset.mem_image_of_mem _ ha)
  have hqone (v : ↥(boxQuotientClasses m cls)) (hv : v ∈ S) : q' v = 1 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have hfilter : Finset.univ.filter (fun b : BoxSite d m => boxClassOfSite cls b = boxClassOfSite cls a) = {a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun he => (hsingle a ha b he.symm).symm, fun he => congrArg _ he⟩
    unfold q' wiredFiniteField
    rw [hfilter, Finset.sum_singleton, hone a ha]
  have hqeq (v : ↥(boxQuotientClasses m cls)) (hv : v ∉ S) : q v = q' v := by
    unfold q q' wiredFiniteField
    apply Finset.sum_congr rfl
    intro a ha
    have haT : a.val ∉ T := by
      rintro h
      obtain ⟨a', ha', he⟩ := Finset.mem_image.mp h
      have h' : a' = a := Subtype.ext he
      exact hv (Finset.mem_image.mpr ⟨a', ha', h' ▸ (Finset.mem_filter.mp ha).2⟩)
    exact (if_neg haT).symm
  have hmark := (boxGhostMarkMass_contains_eq_wiredFieldPattern β t' E ω U).symm.trans
    (boxGhostMarkMass_contains_eq_finite_ghost ω β t' U hU hω)
  have heq' : wiredFieldPattern β (boxSites d m) T E t' ω = ghostPatternProbability H w q' S := by
    rw [Finset.prod_eq_one hone, Finset.prod_eq_one hqone, one_mul, one_mul,
      finiteBoxBulkWeight_independent_field _ _ _ t' (fun _ => 1)] at hmark
    exact hmark
  have hZ (r : Lattice d → ℝ) : wiredFieldPartition β (boxSites d m) E r ω =
      ghostPatternWeight H w (wiredFiniteField m cls r) ∅ :=
    (wiredFieldPartition_eq_finite_ghost (m := m) ω β r).trans (by
      rw [finiteBoxBulkWeight_independent_field _ _ _ r (fun _ => 1)])
  have hZpos (r : Lattice d → ℝ) (hr : ∀ x, 0 ≤ r x) :
      wiredFieldPartition β (boxSites d m) E r ω ≠ 0 := by
    rw [← boxGhostPartition_eq_wiredFieldPartition]
    exact (boxGhostMarkMass_partition_pos cls E _ (fun l => by cases l with
      | inl e => exact hβ
      | inr x => exact hr x)).ne'
  change wiredFieldPattern β (boxSites d m) T E t ω = ghostPatternProbability H w q S
  apply mul_right_cancel₀ (hZpos t ht)
  calc
    _ = wiredFieldPattern β (boxSites d m) T E t' ω * wiredFieldPartition β (boxSites d m) E t' ω :=
      wiredFieldPattern_mul_partition_congr β hβ E ω T t t' ht ht' (fun _ hx => (if_neg hx).symm)
    _ = ghostPatternWeight H w q' S := by
      have hz := hZpos t' ht'
      rw [hZ t'] at hz
      rw [heq', hZ t', ghostPatternProbability, div_mul_cancel₀ _ hz]
    _ = ghostPatternWeight H w q S := (ghostPatternWeight_field_congr H w q q' S hqeq).symm
    _ = _ := by
      have hz := hZpos t ht
      rw [hZ t] at hz
      rw [hZ t, ghostPatternProbability, div_mul_cancel₀ _ hz]

set_option maxHeartbeats 800000 in
/-- The finite wired conditional probabilities satisfy the compact-field
squeeze for every interior lattice pattern. The lower field can vanish
on some or all sites. -/
theorem wiredFieldPattern_compact_comparison
    (star : WeightedForestStarStability) (negativeAssociation : StrongRayleighNegativeAssociation)
    {d m : ℕ} (ω : Configuration d) (hω : IsLatticeForest ω) {β : ℝ} (hβ : 0 < β)
    (t Δ : Lattice d → ℝ) (ht : ∀ a, 0 ≤ t a) (hΔ : ∀ a ∈ boxSites d m, 0 < Δ a)
    (U : Finset (Lattice d)) (hU : U ⊆ boxInterior d m) :
    let p S := wiredFieldPattern β (boxSites d m) S (boxEdges d m) (fun a => t a + Δ a) ω
    let q S := wiredFieldPattern β (boxSites d m) S (boxEdges d m) t ω
    0 ≤ q U - p U ∧ q U - p U ≤ (2 * (U.card : ℝ)) ^ (U.card - 1) *
      ∑ i ∈ U, (q {i} - p {i}) := by
  classical
  let E := boxEdges d m
  let cls := wiredExteriorClass E ω
  let H := torusBulk (finiteBoxGhostHost m cls E)
  let w := finiteBoxBulkWeight m cls E (boxMarkEdgeWeight β (fun _ => 1))
  let p (S : Finset (Lattice d)) := wiredFieldPattern β (boxSites d m) S E (fun a => t a + Δ a) ω
  let q (S : Finset (Lattice d)) := wiredFieldPattern β (boxSites d m) S E t ω
  -- Outside the box, only a nonnegative extension of the increment is
  -- needed in the field identification.
  let inc (a : Lattice d) := if a ∈ boxSites d m then Δ a else 0
  let t' (a : Lattice d) := t a + inc a
  let e (a : BoxSite d m) := boxClassOfSite cls a
  let toSite (a : ↥U) : BoxSite d m := ⟨a.val, boxInterior_subset_boxSites d m (hU a.property)⟩
  let X := U.attach.image toSite
  let S := X.image e
  have hX : X.image Subtype.val = U := by
    ext a
    simp [X, toSite, Finset.mem_image]
    exact fun ha => boxInterior_subset_boxSites d m (hU ha)
  have hXin (a : BoxSite d m) (ha : a ∈ X) : a.val ∈ boxInterior d m :=
    hU (hX ▸ Finset.mem_image_of_mem Subtype.val ha)
  have hEinj : Set.InjOn e (↑X : Set (BoxSite d m)) := by
    intro a ha b _ hab
    exact Subtype.ext ((wiredExteriorClass_eq_iff_of_mem_boxInterior hω (hXin a ha)).mp
      (congrArg Subtype.val hab))
  have hcard : S.card = U.card := by
    calc
      S.card = X.card := Finset.card_image_of_injOn hEinj
      _ = (X.image Subtype.val).card := (Finset.card_image_of_injOn Subtype.val_injective.injOn).symm
      _ = U.card := congrArg Finset.card hX
  have hwL (l : BoxGhostLabel d) : 0 < boxMarkEdgeWeight β (fun _ => 1) l := by
    cases l
    · exact hβ
    · exact zero_lt_one
  have hw (s : Sym2 (↥(boxQuotientClasses m cls))) : 0 ≤ w s :=
    Finset.sum_nonneg fun l _ => (hwL l).le
  have hwE : ∀ s ∈ H.edgeSet, 0 < w s := fun _ hs =>
    finiteBoxBulkWeight_pos cls E _ (fun l _ => hwL l) hs
  have hinc (a : Lattice d) : 0 ≤ inc a := by
    by_cases ha : a ∈ boxSites d m
    · simpa [inc, ha] using (hΔ a ha).le
    · simp [inc, ha]
  have ht' (a : Lattice d) : 0 ≤ t' a := add_nonneg (ht a) (hinc a)
  have hq (v : ↥(boxQuotientClasses m cls)) : 0 ≤ wiredFiniteField m cls t v :=
    Finset.sum_nonneg fun a _ => ht a.val
  have hp (v : ↥(boxQuotientClasses m cls)) : 0 < wiredFiniteField m cls inc v := by
    obtain ⟨a, ha⟩ := boxClassOfSite_surjective cls v
    apply Finset.sum_pos (fun b _ => ?_) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    simpa [inc, b.property] using hΔ b.val b.property
  have hplus : (fun a => wiredFiniteField m cls t a + wiredFiniteField m cls inc a) =
      wiredFiniteField m cls t' := by
    funext a
    simp only [wiredFiniteField, t', Finset.sum_add_distrib]
  have hweight (B : Finset (Lattice d)) (hB : B ⊆ boxSites d m)
      (c : Lattice d → Set (Lattice d)) :
      weightedClassFieldWeight B c t' = weightedClassFieldWeight B c (fun a => t a + Δ a) := by
    unfold weightedClassFieldWeight
    apply Finset.prod_congr rfl
    intro C _
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    change t a + inc a = t a + Δ a
    rw [show inc a = Δ a from if_pos (hB (Finset.mem_filter.mp ha).1)]
  have hfield (Z : Finset (Lattice d)) : wiredFieldPattern β (boxSites d m) Z E t' ω = p Z := by
    unfold wiredFieldPattern p
    dsimp only
    congr 1
    · apply Finset.sum_congr rfl
      intro B _
      let c := wiredAugmentedClass (replaceInterior E B ω)
      have hB' : remainingMarkSites (boxSites d m) Z c ⊆ boxSites d m := Finset.filter_subset _ _
      rw [hweight _ hB' c]
    · apply Finset.sum_congr rfl
      intro B _
      rw [hweight _ Finset.Subset.rfl _]
  have hmainSmall : q U = ghostPatternProbability H w (wiredFiniteField m cls t) S := by
    have h := wiredFieldPattern_eq_finite_ghost ω hβ.le t ht X hXin hω
    change q (X.image Subtype.val) = _ at h
    rwa [hX] at h
  have hmainLarge : p U = ghostPatternProbability H w (wiredFiniteField m cls t') S := by
    have h := wiredFieldPattern_eq_finite_ghost ω hβ.le t' ht' X hXin hω
    change wiredFieldPattern β (boxSites d m) (X.image Subtype.val) E t' ω = _ at h
    rwa [hX, hfield] at h
  have hsingle (a : BoxSite d m) (ha : a ∈ X) :
      ghostPatternProbability H w (wiredFiniteField m cls t) {e a} -
        ghostPatternProbability H w (wiredFiniteField m cls t') {e a} = q {a.val} - p {a.val} := by
    have hSa : ∀ x ∈ ({a} : Finset (BoxSite d m)), x.val ∈ boxInterior d m := by simpa using hXin a ha
    have hl := wiredFieldPattern_eq_finite_ghost ω hβ.le t ht {a} hSa hω
    have hr := wiredFieldPattern_eq_finite_ghost ω hβ.le t' ht' {a} hSa hω
    simp only [Finset.image_singleton] at hl hr
    rw [← hl, ← hr, hfield]
  have hsum : (∑ v ∈ S, (ghostPatternProbability H w (wiredFiniteField m cls t) {v} -
      ghostPatternProbability H w (wiredFiniteField m cls t') {v})) =
      ∑ a ∈ U, (q {a} - p {a}) := by
    calc
      _ = ∑ a ∈ X, (ghostPatternProbability H w (wiredFiniteField m cls t) {e a} -
          ghostPatternProbability H w (wiredFiniteField m cls t') {e a}) := Finset.sum_image hEinj
      _ = ∑ a ∈ X, (q {a.val} - p {a.val}) := Finset.sum_congr rfl hsingle
      _ = ∑ a ∈ X.image Subtype.val, (q {a} - p {a}) :=
        (Finset.sum_image (s := X) (f := fun a : Lattice d => q {a} - p {a})
          Subtype.val_injective.injOn).symm
      _ = _ := congrArg (fun A => ∑ a ∈ A, (q {a} - p {a})) hX
  have h := ghostPattern_compact_comparison_default star negativeAssociation H w hw hwE
    (wiredFiniteField m cls t) (wiredFiniteField m cls inc) hq hp S
  dsimp only at h
  rw [hplus, ← hmainSmall, ← hmainLarge, hcard, hsum] at h
  exact h

end ArborealGas
