import ArborealGas.PartitionDeletion
import ArborealGas.WiredFieldMerge
import ArborealGas.WiredPartitionPressure

/-!
# Removing boundary candidates from the wired field moment

Deleting occupied boundary labels splits wired classes, so the field
factor can only increase. Each deleted label costs a factor of at most
one plus the inverse temperature.
-/

namespace ArborealGas

open scoped BigOperators

theorem replaceInterior_mono {d : ℕ} (E : Finset (Sym2 (Lattice d)))
    (ω : Configuration d) {A B : Finset (Sym2 (Lattice d))} (h : A ⊆ B) :
    @LE.le (SimpleGraph (Lattice d)) inferInstance (replaceInterior E A ω)
      (replaceInterior E B ω) :=
  sup_le_sup_left (SimpleGraph.fromEdgeSet_mono h) _

/-- The conditional field moment is bounded by the ratio of the retained
field and field-free sums, at the cost of the deleted physical labels.
Both retained sums use the same exterior connection classes. -/
theorem wiredFieldMoment_le_retained {d : ℕ} {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (V : Finset (Lattice d)) (R S : Finset (Sym2 (Lattice d))) (ω : Configuration d) :
    let E := S ∪ R
    (∑ B ∈ E.powerset, (wiredLocalProbability β E B ω).toReal *
      wiredFieldWeight V h (replaceInterior E B ω)) ≤
    ((1 + β) ^ S.card * ∑ B ∈ R.powerset, wiredWeight β E B ω *
      wiredFieldWeight V h (replaceInterior E B ω)) /
      (∑ B ∈ R.powerset, wiredWeight β E B ω) := by
  classical
  let E := S ∪ R
  let Z₀ := ∑ B ∈ R.powerset, wiredWeight β E B ω
  let f B := wiredWeight β E B ω * wiredFieldWeight V h (replaceInterior E B ω)
  have hP := wiredPartition_pos β hβ E ω
  have hf B : 0 ≤ f B := mul_nonneg (wiredWeight_nonneg β hβ E B ω)
    ((zero_lt_one.trans_le (wiredFieldWeight_one_le V hh _)).le)
  have hErase (a) (A) (ha : a ∉ A) : f (insert a A) ≤ β * f A := by
    unfold f wiredWeight
    by_cases hI : wiredAdmissible E (insert a A) ω
    · have hA := wiredAdmissible_mono (Finset.subset_insert a A) hI
      simp only [hI, hA, if_true, Finset.card_insert_of_not_mem ha, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (wiredFieldWeight_antitone V hh (replaceInterior_mono E ω (Finset.subset_insert a A)))
          (pow_nonneg hβ _)) hβ
    · exact (by simpa only [hI, if_false, zero_mul] using mul_nonneg hβ (hf A))
  have hNum := sum_powerset_union_le_of_erase (fun _ => β) (fun _ => hβ) f hf hErase R S
  rw [Finset.prod_const] at hNum
  have hden : Z₀ ≤ wiredPartition β E ω := by
    unfold Z₀ wiredPartition
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr Finset.subset_union_right)
      (fun B _ _ => wiredWeight_nonneg β hβ E B ω)
  have hden_pos : 0 < Z₀ := by
    apply zero_lt_one.trans_le
    have h := Finset.single_le_sum (f := fun B => wiredWeight β E B ω)
      (fun B _ => wiredWeight_nonneg β hβ E B ω) (Finset.empty_mem_powerset R)
    simpa only [Z₀, wiredWeight, wiredAdmissible_empty, if_true, Finset.card_empty, pow_zero] using h
  have hNorm (B) (hB : B ∈ E.powerset) :
      (wiredLocalProbability β E B ω).toReal * wiredFieldWeight V h (replaceInterior E B ω) =
        f B / wiredPartition β E ω := by
    unfold wiredLocalProbability
    rw [if_pos (Finset.mem_powerset.mp hB),
      ENNReal.toReal_ofReal (div_nonneg (wiredWeight_nonneg β hβ E B ω) hP.le), div_mul_eq_mul_div₀]
  change (∑ B ∈ E.powerset, _) ≤ ((1 + β) ^ S.card * ∑ B ∈ R.powerset, f B) / Z₀
  rw [Finset.sum_congr rfl hNorm, ← Finset.sum_div]
  exact (div_le_div_of_nonneg_right hNum hP.le).trans
    (div_le_div_of_nonneg_left
      (mul_nonneg (pow_nonneg (add_nonneg zero_le_one hβ) _)
        (Finset.sum_nonneg fun B _ => hf B)) hden_pos hden)

end ArborealGas
