import ArborealGas.FiniteFieldWeight
import ArborealGas.PressureProof

/-!
# Monotonicity of wired field factors

Inserting occupied edges can merge finite trees, attach them to infinity,
or join infinite trees. In each case the partition into wired classes
only coarsens.
-/

namespace ArborealGas

theorem tree_subset_of_le_configuration {d : ℕ} {ω η : Configuration d}
    (h : @LE.le (SimpleGraph (Lattice d)) inferInstance ω η)
    (a : Lattice d) : tree ω a ⊆ tree η a := by
  intro b hb
  change ω.connectedComponentMk b = ω.connectedComponentMk a at hb
  change η.connectedComponentMk b = η.connectedComponentMk a
  rw [SimpleGraph.ConnectedComponent.eq] at hb ⊢
  exact SimpleGraph.Reachable.mono h hb

theorem wiredAugmentedClass_eq_of_le {d : ℕ} {ω η : Configuration d}
    (h : @LE.le (SimpleGraph (Lattice d)) inferInstance ω η) {a b : Lattice d}
    (he : wiredAugmentedClass ω a = wiredAugmentedClass ω b) :
    wiredAugmentedClass η a = wiredAugmentedClass η b := by
  rw [wiredAugmentedClass_eq_iff] at he ⊢
  rcases he with he | ⟨ha, hb⟩
  · rw [tree_eq_iff_reachable] at he
    exact Or.inl ((tree_eq_iff_reachable η a b).mpr (SimpleGraph.Reachable.mono h he))
  · exact Or.inr ⟨ha.mono (tree_subset_of_le_configuration h a),
      hb.mono (tree_subset_of_le_configuration h b)⟩

theorem wiredFieldWeight_eq_classFieldWeight {d : ℕ} (V : Finset (Lattice d))
    (h : ℝ) (ζ : Configuration d) :
    wiredFieldWeight V h ζ = classFieldWeight V (augmentedSection V ζ) h := by
  classical
  unfold wiredFieldWeight classFieldWeight
  refine Finset.prod_congr rfl fun C hC => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
  have hf : V.filter (fun b => augmentedSection V ζ b = augmentedSection V ζ a) =
      augmentedSection V ζ a := by
    ext b
    rw [Finset.mem_filter]
    change (b ∈ V ∧ augmentedSection V ζ b = augmentedSection V ζ a) ↔
      b ∈ V.filter (fun x => x ∈ wiredAugmentedClass ζ a)
    rw [Finset.mem_filter]
    exact and_congr_right fun hb =>
      (augmentedSection_eq_iff_of_mem ζ V hb).trans (mem_wiredAugmentedClass_iff ζ b a).symm
  rw [hf]

/-- The field factor is decreasing as the physical forest acquires edges. -/
theorem wiredFieldWeight_antitone {d : ℕ} (V : Finset (Lattice d)) {h : ℝ} (hh : 0 ≤ h)
    {ω η : Configuration d}
    (hωη : @LE.le (SimpleGraph (Lattice d)) inferInstance ω η) :
    wiredFieldWeight V h η ≤ wiredFieldWeight V h ω := by
  classical
  let merge (C : Finset (Lattice d)) :=
    if e : ∃ a ∈ V, augmentedSection V ω a = C then augmentedSection V η e.choose else ∅
  have hm (a : Lattice d) (ha : a ∈ V) :
      (merge ∘ augmentedSection V ω) a = augmentedSection V η a := by
    let e : ∃ b ∈ V, augmentedSection V ω b = augmentedSection V ω a := ⟨a, ha, rfl⟩
    change (if e : ∃ b ∈ V, augmentedSection V ω b = augmentedSection V ω a
      then augmentedSection V η e.choose else ∅) = _
    rw [dif_pos e]
    exact (augmentedSection_eq_iff_of_mem η V e.choose_spec.1).mpr
      (wiredAugmentedClass_eq_of_le hωη
        ((augmentedSection_eq_iff_of_mem ω V e.choose_spec.1).mp e.choose_spec.2))
  rw [wiredFieldWeight_eq_classFieldWeight, wiredFieldWeight_eq_classFieldWeight,
    ← classFieldWeight_congr V hm]
  exact classFieldWeight_merge_le V _ _ hh

end ArborealGas
