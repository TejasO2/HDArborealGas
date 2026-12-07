import ArborealGas.Forest

/-! Count bounds are measurable because finite lower bounds on the number of infinite
components can be tested using countably many tuples of representative sites. -/

namespace ArborealGas

open MeasureTheory
open scoped ENat

/-- The event that there are at least k different infinite components. -/
def atLeastInfiniteTrees (d k : ℕ) : Set (Configuration d) :=
  {ω | (k : ℕ∞) ≤ (infiniteTrees ω).encard}

private theorem representatives_of_embedding {d k : ℕ} {ω : Configuration d}
    (e : Fin k ↪ infiniteTrees ω) :
    ∃ f : Fin k → Lattice d, (∀ i, ω ∈ percolatesAt (f i)) ∧
      (∀ i j, i ≠ j → ω ∉ sameInfinite (f i) (f j)) := by
  have hT (i : Fin k) : (e i).val ∈ infiniteTrees ω := (e i).property
  change ∀ i : Fin k, ∃ a : Lattice d, (e i).val = tree ω a ∧
    ((e i).val : Set (Lattice d)).Infinite at hT
  choose f hf hTInf using hT
  have hfInf (i : Fin k) : ω ∈ percolatesAt (f i) := by
    change (tree ω (f i)).Infinite
    exact hf i ▸ hTInf i
  refine ⟨f, hfInf, ?_⟩
  intro i j hij hi
  have ht : tree ω (f i) = tree ω (f j) := hi.1
  have hEq : (e i).val = (e j).val := (hf i).trans (ht.trans (hf j).symm)
  exact hij (e.injective (Subtype.ext hEq))

/-- The edge events for representative sites characterize count bounds. -/
theorem atLeastInfiniteTrees_iff_representatives {d k : ℕ} (ω : Configuration d) :
    ω ∈ atLeastInfiniteTrees d k ↔ ∃ f : Fin k → Lattice d,
      (∀ i, ω ∈ percolatesAt (f i)) ∧
      (∀ i j, i ≠ j → ω ∉ sameInfinite (f i) (f j)) := by
  classical
  change (k : ℕ∞) ≤ (infiniteTrees ω).encard ↔ _
  obtain hFin | hInf := (infiniteTrees ω).finite_or_infinite
  · rw [← hFin.cast_ncard_eq, Nat.cast_le]
    constructor
    · intro hk
      letI : Finite (infiniteTrees ω) := hFin.to_subtype
      let e := Finite.equivFinOfCardEq (Set.Nat.card_coe_set_eq (infiniteTrees ω))
      exact representatives_of_embedding ((Fin.castLEEmb hk).trans e.symm.toEmbedding)
    · intro ⟨f, hfInf, hfDiff⟩
      let v := fun i : Fin k => tree ω (f i)
      have hMaps : ∀ i : Fin k, i ∈ (Set.univ : Set (Fin k)) →
          v i ∈ infiniteTrees ω :=
        fun i _ => ⟨f i, rfl, hfInf i⟩
      have hInj : (Set.univ : Set (Fin k)).InjOn v := by
        intro i _ j _ hij
        by_cases h : i = j
        · exact h
        · exact (hfDiff i j h ⟨hij, hfInf i⟩).elim
      simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
        Set.ncard_le_ncard_of_injOn v hMaps hInj hFin
  · rw [hInf.encard_eq]
    refine ⟨fun _ => ?_, fun _ => le_top⟩
    let e := hInf.natEmbedding (infiniteTrees ω)
    let e0 : Fin k ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    exact representatives_of_embedding (e0.trans e)

/-- The event of at least k infinite components is measurable. -/
theorem measurableSet_atLeastInfiniteTrees_of_pair {d : ℕ}
    (hSite : ∀ a : Lattice d, MeasurableSet (percolatesAt a))
    (hPair : ∀ a b : Lattice d, MeasurableSet (sameInfinite a b))
    (k : ℕ) : MeasurableSet (atLeastInfiniteTrees d k) := by
  classical
  have hEvent : atLeastInfiniteTrees d k = ⋃ f : Fin k → Lattice d,
      (⋂ i, percolatesAt (f i)) ∩ (⋂ i, ⋂ j, ⋂ _ : i ≠ j, (sameInfinite (f i) (f j))ᶜ) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
    exact atLeastInfiniteTrees_iff_representatives ω
  rw [hEvent]
  exact MeasurableSet.iUnion fun f => (MeasurableSet.iInter fun i => hSite (f i)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hPair (f i) (f j)).compl)

private lemma infinite_of_atLeast_all {d : ℕ} {ω : Configuration d}
    (h : ∀ k, ω ∈ atLeastInfiniteTrees d k) : (infiniteTrees ω).Infinite := by
  intro hFin
  have hk := h ((infiniteTrees ω).ncard + 1)
  change (((infiniteTrees ω).ncard + 1 : ℕ) : ℕ∞) ≤ (infiniteTrees ω).encard at hk
  rw [← hFin.cast_ncard_eq, Nat.cast_le] at hk
  omega

/-- A forest has infinitely many infinite trees if and only if it has arbitrarily
large tuples of sites in different infinite trees. -/
theorem infiniteTrees_iff_representatives {d : ℕ} (ω : Configuration d) :
    (infiniteTrees ω).Infinite ↔ ∀ k : ℕ, ∃ f : Fin k → Lattice d,
      (∀ i, ω ∈ percolatesAt (f i)) ∧
      (∀ i j, i ≠ j → ω ∉ sameInfinite (f i) (f j)) := by
  simp_rw [← atLeastInfiniteTrees_iff_representatives]
  exact ⟨fun h k => by
    change (k : ℕ∞) ≤ (infiniteTrees ω).encard
    rw [h.encard_eq]
    exact le_top,
    infinite_of_atLeast_all⟩

/-- The event of infinitely many infinite components is measurable. -/
theorem measurableSet_infiniteTreeEvent_of_pair {d : ℕ}
    (hSite : ∀ a : Lattice d, MeasurableSet (percolatesAt a))
    (hPair : ∀ a b : Lattice d, MeasurableSet (sameInfinite a b)) :
    MeasurableSet (infiniteTreeEvent d) := by
  have hEvent : infiniteTreeEvent d = ⋂ k : ℕ, atLeastInfiniteTrees d k := by
    ext ω
    simp only [infiniteTreeEvent, Set.mem_setOf_eq, Set.mem_iInter,
      atLeastInfiniteTrees_iff_representatives]
    exact infiniteTrees_iff_representatives ω
  rw [hEvent]
  exact MeasurableSet.iInter (measurableSet_atLeastInfiniteTrees_of_pair hSite hPair)

private lemma count_of_atLeast_and_not_succ {d k : ℕ} {ω : Configuration d}
    (hbig : ω ∈ atLeastInfiniteTrees d k)
    (hsmall : ω ∉ atLeastInfiniteTrees d (k + 1)) :
    (infiniteTrees ω).Finite ∧ (infiniteTrees ω).ncard = k := by
  change (k : ℕ∞) ≤ (infiniteTrees ω).encard at hbig
  change ¬ (((k + 1 : ℕ) : ℕ∞) ≤ (infiniteTrees ω).encard) at hsmall
  obtain hFin | hInf := (infiniteTrees ω).finite_or_infinite
  · rw [← hFin.cast_ncard_eq, Nat.cast_le] at hbig hsmall
    exact ⟨hFin, by omega⟩
  · exact (hsmall (hInf.encard_eq ▸ le_top)).elim

/-- The pulled-back graph under the lattice translation a ↦ a + v. -/
def translateConfiguration {d : ℕ} (v : Lattice d) (ω : Configuration d) :
    Configuration d :=
  ω.comap (fun a => a + v)

private def vertexTranslation {d : ℕ} (v : Lattice d) : Lattice d ≃ Lattice d where
  toFun a := a + v
  invFun a := a - v
  left_inv a := add_sub_cancel_right a v
  right_inv a := sub_add_cancel a v

private def translateIso {d : ℕ} (v : Lattice d) (ω : Configuration d) :
    translateConfiguration v ω ≃g ω :=
  SimpleGraph.Iso.comap (vertexTranslation v) ω

private lemma tree_preimage_iso {d : ℕ} {ω ω' : Configuration d} (φ : ω ≃g ω')
    (a : Lattice d) : tree ω a = φ ⁻¹' tree ω' (φ a) := by
  ext b
  simp only [tree, Set.mem_preimage, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq]
  exact SimpleGraph.Iso.reachable_iff.symm

private lemma tree_infinite_iso {d : ℕ} {ω ω' : Configuration d} (φ : ω ≃g ω')
    (a : Lattice d) : (tree ω a).Infinite ↔ (tree ω' (φ a)).Infinite := by
  rw [tree_preimage_iso φ, Set.Infinite, Set.Infinite]
  exact not_congr ⟨fun h => h.of_preimage φ.surjective,
    fun h => h.preimage_embedding φ.toEquiv.toEmbedding⟩

private lemma tree_eq_iso {d : ℕ} {ω ω' : Configuration d} (φ : ω ≃g ω')
    (a b : Lattice d) : tree ω a = tree ω b ↔ tree ω' (φ a) = tree ω' (φ b) := by
  simp only [tree, SimpleGraph.ConnectedComponent.supp_inj, SimpleGraph.ConnectedComponent.eq]
  exact SimpleGraph.Iso.reachable_iff.symm

private lemma atLeastInfiniteTrees_iso_forward {d k : ℕ} {ω ω' : Configuration d}
    (φ : ω ≃g ω') (h : ω ∈ atLeastInfiniteTrees d k) :
    ω' ∈ atLeastInfiniteTrees d k := by
  obtain ⟨f, hi, hpair⟩ := (atLeastInfiniteTrees_iff_representatives ω).mp h
  apply (atLeastInfiniteTrees_iff_representatives ω').mpr
  refine ⟨fun i => φ (f i), fun i => (tree_infinite_iso φ _).mp (hi i), ?_⟩
  intro i j hne hp
  exact hpair i j hne ⟨(tree_eq_iso φ _ _).mpr hp.1, hi i⟩

/-- Each count threshold is translation invariant. -/
theorem preimage_translate_atLeastInfiniteTrees {d : ℕ} (v : Lattice d) (k : ℕ) :
    translateConfiguration v ⁻¹' atLeastInfiniteTrees d k = atLeastInfiniteTrees d k := by
  ext ω
  use atLeastInfiniteTrees_iso_forward (translateIso v ω),
    atLeastInfiniteTrees_iso_forward (translateIso v ω).symm

/-- A site percolates in the translated graph exactly when the translated site
percolates in the original graph. -/
theorem preimage_translate_percolatesAt {d : ℕ} (v a : Lattice d) :
    translateConfiguration v ⁻¹' percolatesAt a = percolatesAt (a + v) := by
  ext ω
  exact tree_infinite_iso (translateIso v ω) a

/-- Infinite-tree connection has the same translation covariance as its two sites. -/
theorem preimage_translate_sameInfinite {d : ℕ} (v a b : Lattice d) :
    translateConfiguration v ⁻¹' sameInfinite a b = sameInfinite (a + v) (b + v) := by
  ext ω
  exact and_congr (tree_eq_iso (translateIso v ω) a b) (tree_infinite_iso (translateIso v ω) a)

/-- The coordinate translation sends each edge cylinder to another edge cylinder. -/
theorem measurable_translateConfiguration {d : ℕ} (v : Lattice d) :
    Measurable (translateConfiguration v) := by
  apply measurable_generateFrom
  intro s hs
  obtain ⟨a, b, rfl⟩ := hs
  exact MeasurableSpace.measurableSet_generateFrom ⟨a + v, b + v, rfl⟩

/-- Invariance of the law under all lattice translations. -/
def TranslationInvariantLaw {d : ℕ} (μ : Measure (Configuration d)) : Prop :=
  ∀ v, μ.map (translateConfiguration v) = μ

/-- Every measurable invariant event has probability zero or one. -/
def TranslationErgodicLaw {d : ℕ} (μ : Measure (Configuration d)) : Prop :=
  ∀ s : Set (Configuration d), MeasurableSet s →
    (∀ v, translateConfiguration v ⁻¹' s = s) → μ s = 0 ∨ μ s = 1

private lemma measureReal_preimage_translate {d : ℕ} {μ : Measure (Configuration d)}
    (hstat : TranslationInvariantLaw μ) (v : Lattice d) {s : Set (Configuration d)}
    (hs : MeasurableSet s) :
    μ.real (translateConfiguration v ⁻¹' s) = μ.real s := by
  have h := Measure.map_apply (μ := μ) (measurable_translateConfiguration v) hs
  rw [hstat v] at h
  exact congrArg ENNReal.toReal h.symm

theorem stationary_percolation_density {d : ℕ} {μ : Measure (Configuration d)}
    (hstat : TranslationInvariantLaw μ) (hMeas : MeasurableSet (percolatesAt (0 : Lattice d)))
    (a : Lattice d) :
    μ.real (percolatesAt a) = μ.real (percolatesAt (0 : Lattice d)) := by
  simpa only [preimage_translate_percolatesAt, zero_add] using
    measureReal_preimage_translate hstat a hMeas

theorem stationary_finite_density {d : ℕ} {μ : Measure (Configuration d)}
    (hstat : TranslationInvariantLaw μ) (hMeas : MeasurableSet (percolatesAt (0 : Lattice d)))
    (a : Lattice d) : δ μ {a} = δ μ {0} := by
  unfold δ
  rw [separatedFinite_singleton, separatedFinite_singleton]
  simpa only [Set.preimage_compl, preimage_translate_percolatesAt, zero_add] using
    measureReal_preimage_translate hstat a hMeas.compl

theorem stationary_infiniteTwoPoint {d : ℕ} {μ : Measure (Configuration d)}
    (hstat : TranslationInvariantLaw μ) (hMeas : ∀ x : Lattice d, MeasurableSet (sameInfinite 0 x))
    (a b : Lattice d) : infiniteTwoPoint μ a b = infiniteTwoPoint μ 0 (b - a) := by
  simpa only [infiniteTwoPoint, preimage_translate_sameInfinite, zero_add, sub_add_cancel] using
    measureReal_preimage_translate hstat a (hMeas (b - a))

/-- The event that the number of infinite components is finite and exactly k. -/
theorem measurableSet_exactInfiniteTreeCount_of_pair {d : ℕ}
    (hSite : ∀ a : Lattice d, MeasurableSet (percolatesAt a))
    (hPair : ∀ a b : Lattice d, MeasurableSet (sameInfinite a b))
    (k : ℕ) :
    MeasurableSet {ω : Configuration d | (infiniteTrees ω).Finite ∧ (infiniteTrees ω).ncard = k} := by
  have hEvent :
      {ω : Configuration d | (infiniteTrees ω).Finite ∧ (infiniteTrees ω).ncard = k} =
        atLeastInfiniteTrees d k ∩ (atLeastInfiniteTrees d (k + 1))ᶜ := by
    ext ω
    refine ⟨?_, fun h => count_of_atLeast_and_not_succ h.1 h.2⟩
    rintro ⟨hf, hcard⟩
    change ((k : ℕ∞) ≤ (infiniteTrees ω).encard) ∧
      ¬ (((k + 1 : ℕ) : ℕ∞) ≤ (infiniteTrees ω).encard)
    rw [← hf.cast_ncard_eq, hcard, Nat.cast_le, Nat.cast_le]
    exact ⟨le_rfl, by omega⟩
  rw [hEvent]
  exact (measurableSet_atLeastInfiniteTrees_of_pair hSite hPair k).inter
    (measurableSet_atLeastInfiniteTrees_of_pair hSite hPair (k + 1)).compl

/-- The zero-one law for the invariant count bounds gives an almost sure count.
The hypotheses involve the threshold events, which are measurable by the preceding lemma. -/
theorem countCases_of_zero_one {d : ℕ} (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ] (hmeas : ∀ k, MeasurableSet (atLeastInfiniteTrees d k))
    (h01 : ∀ k, μ (atLeastInfiniteTrees d k) = 0 ∨ μ (atLeastInfiniteTrees d k) = 1) :
    (∀ᵐ ω ∂μ, (infiniteTrees ω).Infinite) ∨ ∃ k : ℕ,
      ∀ᵐ ω ∂μ, (infiniteTrees ω).Finite ∧ (infiniteTrees ω).ncard = k := by
  classical
  by_cases hBad : ∃ k : ℕ, μ (atLeastInfiniteTrees d (k + 1)) = 0
  · let k := Nat.find hBad
    have hsmall : ∀ᵐ ω ∂μ, ω ∉ atLeastInfiniteTrees d (k + 1) :=
      measure_zero_iff_ae_nmem.mp (Nat.find_spec hBad)
    have hBigOne : μ (atLeastInfiniteTrees d k) = 1 := by
      by_cases hk : k = 0
      · have hz : atLeastInfiniteTrees d 0 = Set.univ := by
          simp [atLeastInfiniteTrees]
        rw [hk, hz, measure_univ]
      · have hpos : 0 < k := Nat.pos_of_ne_zero hk
        have hz := Nat.find_min hBad (show k - 1 < Nat.find hBad from by
          change k - 1 < k
          omega)
        exact (h01 k).resolve_left (by simpa only [Nat.sub_add_cancel hpos] using hz)
    have hbig : ∀ᵐ ω ∂μ, ω ∈ atLeastInfiniteTrees d k :=
      (mem_ae_iff_prob_eq_one (hmeas k)).mpr hBigOne
    right
    exact ⟨k, by filter_upwards [hbig, hsmall] with _ h₁ h₂ using count_of_atLeast_and_not_succ h₁ h₂⟩
  · left
    have hAll : ∀ k, μ (atLeastInfiniteTrees d k) = 1 := by
      intro k
      cases k with
      | zero => simp [atLeastInfiniteTrees]
      | succ k => exact (h01 (k + 1)).resolve_left (fun h => hBad ⟨k, h⟩)
    have hAe : ∀ᵐ ω ∂μ, ∀ k, ω ∈ atLeastInfiniteTrees d k :=
      ae_all_iff.mpr (fun k => (mem_ae_iff_prob_eq_one (hmeas k)).mpr (hAll k))
    exact hAe.mono fun _ h => infinite_of_atLeast_all h

theorem countCases_of_translationErgodic {d : ℕ} (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ]
    (hSite : ∀ a : Lattice d, MeasurableSet (percolatesAt a))
    (hPair : ∀ a b : Lattice d, MeasurableSet (sameInfinite a b))
    (hErg : TranslationErgodicLaw μ) :
    (∀ᵐ ω ∂μ, (infiniteTrees ω).Infinite) ∨ ∃ k : ℕ,
      ∀ᵐ ω ∂μ, (infiniteTrees ω).Finite ∧ (infiniteTrees ω).ncard = k := by
  have hMeas := measurableSet_atLeastInfiniteTrees_of_pair hSite hPair
  exact countCases_of_zero_one μ hMeas fun k =>
    hErg (atLeastInfiniteTrees d k) (hMeas k) (fun v => preimage_translate_atLeastInfiniteTrees v k)

end ArborealGas
