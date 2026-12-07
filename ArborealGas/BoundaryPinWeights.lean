import ArborealGas.FinitePartitionPressure

/-! # Conditioning labelled configurations on occupied pin edges -/

namespace ArborealGas

open scoped BigOperators

variable {E : Type*} [DecidableEq E]

private theorem sdiff_union_of_subset {A P : Finset E} (h : P ⊆ A) :
    P ∪ (A \ P) = A := by
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff]
  by_cases he : e ∈ P
  · simp [he, h he]
  · simp [he]

private theorem sdiff_union_of_disjoint {A P : Finset E} (h : Disjoint P A) :
    (P ∪ A) \ P = A := by
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · exact fun ⟨he, hn⟩ => he.resolve_left hn
  · exact fun ha => ⟨Or.inr ha, fun hp => Finset.disjoint_left.mp h hp ha⟩

private theorem disjoint_of_subset_sdiff {A V P : Finset E} (h : A ⊆ V \ P) :
    Disjoint P A :=
  Finset.disjoint_left.mpr fun _ hp ha => (Finset.mem_sdiff.mp (h ha)).2 hp

/-- Removing occupied pin labels is a bijection onto subsets of the free labels. -/
theorem sum_powerset_pinned (V P : Finset E) (hPV : P ⊆ V)
    (f g : Finset E → ℝ) :
    (∑ A ∈ V.powerset, if P ⊆ A then f A * g (A \ P) else 0) =
      ∑ A ∈ (V \ P).powerset, f (P ∪ A) * g A := by
  classical
  have hsub (A : Finset E) (ha : A ∈ (V \ P).powerset) : A ⊆ V \ P := Finset.mem_powerset.mp ha
  have himage : (V \ P).powerset.image (P ∪ ·) = V.powerset.filter (P ⊆ ·) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨Finset.union_subset hPV (fun e he => (Finset.mem_sdiff.mp (hA he)).1),
        Finset.subset_union_left⟩
    · rintro ⟨hB, hPB⟩
      exact ⟨B \ P, fun e he => Finset.mem_sdiff.mpr
        ⟨hB (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2⟩, sdiff_union_of_subset hPB⟩
  have hinj : Set.InjOn (P ∪ ·) (↑(V \ P).powerset : Set (Finset E)) := by
    intro A hA B hB h
    simpa only [sdiff_union_of_disjoint (disjoint_of_subset_sdiff (hsub A hA)),
      sdiff_union_of_disjoint (disjoint_of_subset_sdiff (hsub B hB))] using
        congrArg (fun C : Finset E => C \ P) h
  rw [← Finset.sum_filter, ← himage, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun A hA => by
    rw [sdiff_union_of_disjoint (disjoint_of_subset_sdiff (hsub A hA))]

/-- An admissible labelled configuration has the product of its edge weights. -/
noncomputable def labelledProductWeight (valid : Finset E → Prop) (w : E → ℝ)
    (A : Finset E) : ℝ := by
  classical
  exact if valid A then ∏ e ∈ A, w e else 0

/-- The product weight summed against an observable after requiring all pins. -/
noncomputable def pinnedProductSum (valid : Finset E → Prop) (w : E → ℝ)
    (V P : Finset E) (f : Finset E → ℝ) : ℝ := by
  classical
  exact ∑ A ∈ V.powerset,
    if P ⊆ A then labelledProductWeight valid w A * f (A \ P) else 0

/-- On the core, each occupied set picks up the same product of pin weights.
The excluded free labels are those inadmissible after contraction. -/
theorem pinnedProductSum_eq_core (valid coreValid : Finset E → Prop) (w : E → ℝ)
    (V P J : Finset E) (hPV : P ⊆ V) (hJ : J ⊆ V \ P)
    (hcompat : ∀ A ⊆ V \ P, valid (P ∪ A) ↔ A ⊆ J ∧ coreValid A)
    (f : Finset E → ℝ) :
    pinnedProductSum valid w V P f =
      (∏ e ∈ P, w e) * ∑ A ∈ J.powerset, labelledProductWeight coreValid w A * f A := by
  classical
  unfold pinnedProductSum
  rw [sum_powerset_pinned V P hPV]
  let g (A : Finset E) : ℝ := labelledProductWeight valid w (P ∪ A) * f A
  change (∑ A ∈ (V \ P).powerset, g A) = _
  rw [← Finset.sum_subset (Finset.powerset_mono.mpr hJ) (f := g) (by
    intro A hA hnot
    have hn : ¬ valid (P ∪ A) :=
      fun hv => hnot (Finset.mem_powerset.mpr ((hcompat A (Finset.mem_powerset.mp hA)).mp hv).1)
    simp [g, labelledProductWeight, hn])]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  have hAJ : A ⊆ J := Finset.mem_powerset.mp hA
  have hAV : A ⊆ V \ P := hAJ.trans hJ
  have hv : valid (P ∪ A) ↔ coreValid A := by simpa [hAJ] using hcompat A hAV
  simp only [g, labelledProductWeight, hv]
  by_cases hc : coreValid A
  · simp only [hc, if_true, Finset.prod_union (disjoint_of_subset_sdiff hAV), mul_assoc]
  · simp [hc]

/-- Conditioning and normalization cancel the common weight of the forced
edges. In particular, two forced laws with the same core weights and
admissibility give equal expectations of every core observable. -/
theorem pinnedProductMean_eq_core (valid coreValid : Finset E → Prop) (w : E → ℝ)
    (V P J : Finset E) (hPV : P ⊆ V) (hJ : J ⊆ V \ P)
    (hcompat : ∀ A ⊆ V \ P, valid (P ∪ A) ↔ A ⊆ J ∧ coreValid A)
    (hP : ∀ e ∈ P, w e ≠ 0) (f : Finset E → ℝ) :
    pinnedProductSum valid w V P f / pinnedProductSum valid w V P (fun _ => 1) =
      (∑ A ∈ J.powerset, labelledProductWeight coreValid w A * f A) /
        hereditaryPartition coreValid w J := by
  classical
  rw [pinnedProductSum_eq_core valid coreValid w V P J hPV hJ hcompat f,
    pinnedProductSum_eq_core valid coreValid w V P J hPV hJ hcompat (fun _ => 1)]
  simp only [mul_one]
  change _ = _ / ∑ A ∈ J.powerset, labelledProductWeight coreValid w A
  exact mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr hP)

end ArborealGas
