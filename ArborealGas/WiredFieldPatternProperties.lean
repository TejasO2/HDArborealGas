import ArborealGas.WiredMarkProbability
import ArborealGas.BoundaryKernel
import ArborealGas.GibbsIntegration

/-! # Measurability and bounds of the finite wired field probability -/

namespace ArborealGas

open MeasureTheory
open scoped BigOperators

def boxLiftPattern {d m : ℕ} (U : Finset (Lattice d)) (hU : U ⊆ boxSites d m) :
    Finset (BoxSite d m) := by
  let embed : (↥U) ↪ BoxSite d m := ⟨fun a => ⟨a.val, hU a.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun a : BoxSite d m => a.val) h)⟩
  exact U.attach.map embed

@[simp] theorem boxLiftPattern_card {d m : ℕ} (U : Finset (Lattice d)) (hU : U ⊆ boxSites d m) :
    (boxLiftPattern U hU).card = U.card := by
  simp [boxLiftPattern]

@[simp] theorem boxLiftPattern_image {d m : ℕ} (U : Finset (Lattice d)) (hU : U ⊆ boxSites d m) :
    (boxLiftPattern U hU).image Subtype.val = U := by
  unfold boxLiftPattern
  ext a
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  · intro ha
    exact ⟨⟨a,hU ha⟩, Finset.mem_map.mpr ⟨⟨a,ha⟩, Finset.mem_attach _ _, rfl⟩,rfl⟩

theorem measurableSet_boxGhostLabelledForest_wired {d : ℕ}
    (E : Finset (Sym2 (Lattice d))) (A : Finset (BoxGhostLabel d)) :
    MeasurableSet {ω : Configuration d |
      labelledForest (boxGhostEndpoint (wiredExteriorClass E ω)) (↑A : Set _)} := by
  have hAdm := exteriorMeasurableSpace_le E _ (measurableSet_wiredAdmissible E A.toLeft)
  have hDistinct := (measurableSet_distinctAugmented A.toRight).preimage
    ((measurable_replaceInterior E A.toLeft).mono (exteriorMeasurableSpace_le E) le_rfl)
  have heq : {ω : Configuration d |
      labelledForest (boxGhostEndpoint (wiredExteriorClass E ω)) (↑A : Set _)} =
      {ω | wiredAdmissible E A.toLeft ω} ∩ replaceInterior E A.toLeft ⁻¹' distinctAugmented A.toRight := by
    ext ω
    simpa only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, distinctAugmented,
      Finset.toLeft_disjSum_toRight] using labelledForest_wiredGhost_iff E A.toLeft ω A.toRight
  rw [heq]
  exact hAdm.inter hDistinct

theorem measurable_boxGhostMarkMass_wired {d m : ℕ} (β : ℝ) (t : Lattice d → ℝ)
    (E : Finset (Sym2 (Lattice d))) (X : Finset (BoxSite d m)) :
    Measurable (fun ω => boxGhostMarkMass m (wiredExteriorClass E ω) E (boxMarkEdgeWeight β t) X) := by
  classical
  let w := boxMarkEdgeWeight β t
  have hterm (A : Finset (BoxGhostLabel d)) : Measurable (fun ω => labelledProductWeight
      (fun B => labelledForest (boxGhostEndpoint (wiredExteriorClass E ω)) (↑B : Set _)) w A) := by
    unfold labelledProductWeight
    exact Measurable.ite (measurableSet_boxGhostLabelledForest_wired E A) measurable_const measurable_const
  unfold boxGhostMarkMass weightedObservationMass
  apply Measurable.div
  · apply Finset.measurable_sum
    intro A _
    by_cases hA : boxMarkObservation A = X <;> simp only [hA, if_true, if_false]
    · exact hterm A
    · exact measurable_const
  · exact Finset.measurable_sum _ (fun A _ => hterm A)

theorem measurable_wiredFieldPattern_constant {d m : ℕ} (β : ℝ) {h : ℝ} (hh : 0 < h)
    (E : Finset (Sym2 (Lattice d))) (U : Finset (Lattice d)) (hU : U ⊆ boxSites d m) :
    Measurable (wiredFieldPattern β (boxSites d m) U E (fun _ => h)) := by
  classical
  let X := boxLiftPattern U hU
  let mass (ω : Configuration d) := boxGhostMarkMass m (wiredExteriorClass E ω) E
    (boxMarkEdgeWeight β (fun _ => h))
  have hobs : Measurable (fun ω => markEventWeight (mass ω) (fun A => X ⊆ A)) := by
    unfold markEventWeight
    apply Finset.measurable_sum
    intro A _
    by_cases hA : X ⊆ A <;> simp only [hA, if_true, if_false]
    · exact measurable_boxGhostMarkMass_wired β (fun _ => h) E A
    · exact measurable_const
  have hprob : wiredFieldPattern β (boxSites d m) U E (fun _ => h) = fun ω =>
      markEventWeight (mass ω) (fun A => X ⊆ A) / h ^ U.card := by
    funext ω
    have he := boxGhostMarkMass_contains_eq_wiredFieldPattern β (fun _ => h) E ω X
    have he' : markEventWeight (mass ω) (fun A => X ⊆ A) =
        h ^ U.card * wiredFieldPattern β (boxSites d m) U E (fun _ => h) ω := by
      simpa [mass, X] using he
    rw [he', mul_comm, mul_div_cancel_right₀ _ (pow_pos hh _).ne']
  rw [hprob]
  exact hobs.div measurable_const

theorem weightedClassFieldWeight_one_le {A C : Type*} [DecidableEq A] [DecidableEq C]
    (V : Finset A) (cls : A → C) (t : A → ℝ) (ht : ∀ a, 0 ≤ t a) :
    1 ≤ weightedClassFieldWeight V cls t := by
  classical
  rw [← sum_distinct_weighted_marks_eq_weightedClassFieldWeight]
  have h (M : Finset A) : 0 ≤ if (↑M : Set A).InjOn cls then ∏ a ∈ M, t a else 0 := by
    split
    · exact Finset.prod_nonneg fun a _ => ht a
    · rfl
  simpa [Set.injOn_empty] using Finset.single_le_sum (fun M _ => h M) (Finset.empty_mem_powerset V)

theorem weightedClassFieldWeight_mono {A C : Type*} [DecidableEq A] [DecidableEq C]
    {U V : Finset A} (hUV : U ⊆ V) (cls : A → C) (t : A → ℝ) (ht : ∀ a, 0 ≤ t a) :
    weightedClassFieldWeight U cls t ≤ weightedClassFieldWeight V cls t := by
  classical
  rw [← sum_distinct_weighted_marks_eq_weightedClassFieldWeight,
    ← sum_distinct_weighted_marks_eq_weightedClassFieldWeight]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hUV)
  intro M _ _
  split
  · exact Finset.prod_nonneg fun a _ => ht a
  · rfl

theorem wiredFieldPattern_range {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (V U : Finset (Lattice d)) (E : Finset (Sym2 (Lattice d))) (t : Lattice d → ℝ)
    (ht : ∀ a, 0 ≤ t a) (ω : Configuration d) :
    0 ≤ wiredFieldPattern β V U E t ω ∧ wiredFieldPattern β V U E t ω ≤ 1 := by
  classical
  unfold wiredFieldPattern
  let cls (B : Finset (Sym2 (Lattice d))) := wiredAugmentedClass (replaceInterior E B ω)
  let den (B : Finset (Sym2 (Lattice d))) := wiredWeight β E B ω * weightedClassFieldWeight V (cls B) t
  have hden (B : Finset (Sym2 (Lattice d))) : 0 ≤ den B := mul_nonneg
    (wiredWeight_nonneg β hβ E B ω) (zero_le_one.trans (weightedClassFieldWeight_one_le V _ t ht))
  have hden0 : 0 < ∑ B ∈ E.powerset, den B := by
    have h := Finset.single_le_sum (f := den) (fun B _ => hden B) (Finset.empty_mem_powerset E)
    have h0 : 1 ≤ den ∅ := by
      simp [den, wiredWeight, wiredAdmissible_empty, weightedClassFieldWeight_one_le _ _ _ ht]
    exact zero_lt_one.trans_le (h0.trans h)
  constructor
  · apply div_nonneg _ hden0.le
    apply Finset.sum_nonneg
    intro B _
    apply mul_nonneg (wiredWeight_nonneg β hβ E B ω)
    split
    · exact zero_le_one.trans (weightedClassFieldWeight_one_le _ _ t ht)
    · rfl
  · apply (div_le_one hden0).mpr
    apply Finset.sum_le_sum
    intro B _
    apply mul_le_mul_of_nonneg_left _ (wiredWeight_nonneg β hβ E B ω)
    split
    · exact weightedClassFieldWeight_mono (Finset.filter_subset _ _) _ t ht
    · exact zero_le_one.trans (weightedClassFieldWeight_one_le _ _ t ht)

end ArborealGas
