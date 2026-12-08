import ArborealGas.FiniteEdgeLaw

/-!
# Recovering the joint law of finite trees and infinite sites

A sealed forest pattern fixes all edges touching a finite set and opens
only prescribed edges within it. Compatible sealed patterns combine by
union. Their indicator law therefore follows from their individual
probabilities, and the indicators recover the whole finite forest,
including isolated vertices.
-/

namespace ArborealGas

open Classical MeasureTheory Set SimpleGraph
open scoped Sym2

/-- The occupied edges touching `S` are exactly `B`, and every edge of
`B` stays inside `S`. -/
def sealedForestEvent {d : ℕ} (S : Finset (Lattice d)) (B : Finset (Sym2 (Lattice d))) :
    Set (Configuration d) :=
  interiorConfigurationEvent (incidentEdges S) B ∩ {_ω | ∀ e ∈ B, ∀ a ∈ e, a ∈ S}

theorem measurableSet_sealedForestEvent {d : ℕ} (S : Finset (Lattice d))
    (B : Finset (Sym2 (Lattice d))) :
    MeasurableSet (sealedForestEvent S B) :=
  (measurableSet_interiorConfigurationEvent _ _).inter (MeasurableSet.const _)

private theorem sealedForestEvent_mem_iff {d : ℕ} {S : Finset (Lattice d)}
    {B : Finset (Sym2 (Lattice d))} {ω : Configuration d} :
    ω ∈ sealedForestEvent S B ↔
      ω.edgeSet ∩ (↑(incidentEdges S) : Set (Sym2 (Lattice d))) = ↑B ∧
        ∀ e ∈ B, ∀ a ∈ e, a ∈ S :=
  Iff.rfl

private theorem sealed_mem_edge_iff {d : ℕ} {S : Finset (Lattice d)}
    {B : Finset (Sym2 (Lattice d))} {ω : Configuration d} (h : ω ∈ sealedForestEvent S B)
    (e : Sym2 (Lattice d)) : e ∈ B ↔ e ∈ ω.edgeSet ∧ e ∈ incidentEdges S := by
  rw [← Finset.mem_coe, ← (sealedForestEvent_mem_iff.mp h).1]
  rfl

/-- The laws of all exact sealed patterns are determined by `δ`. -/
theorem measure_sealedForestEvent_congr {d : ℕ} {β : ℝ}
    {μ ν : Measure (Configuration d)} (hμ : IsWiredGibbs β μ) (hν : IsWiredGibbs β ν)
    (hδ : δ μ = δ ν) (S : Finset (Lattice d)) (B : Finset (Sym2 (Lattice d))) :
    μ (sealedForestEvent S B) = ν (sealedForestEvent S B) := by
  by_cases hGood : B ⊆ incidentEdges S ∧ (∀ e ∈ B, ∀ a ∈ e, a ∈ S) ∧
      (SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d)))).IsAcyclic
  · obtain ⟨hB,hInside,hForest⟩ := hGood
    have he : sealedForestEvent S B = interiorConfigurationEvent (incidentEdges S) B := by
      ext ω
      exact ⟨And.left, fun h => ⟨h,hInside⟩⟩
    rw [he, hμ.measure_sealed_forest _ _ hB hInside hForest,
      hν.measure_sealed_forest _ _ hB hInside hForest, measure_isolated_sites_congr hμ hν hδ]
  · have hzero (ρ : Measure (Configuration d)) (hρ : IsWiredGibbs β ρ) :
        ρ (sealedForestEvent S B) = 0 := by
      apply measure_zero_iff_ae_nmem.mpr
      filter_upwards [hρ.2.2.1] with ω hω
      intro h
      have hle : SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Lattice d))) ≤
          (ω : SimpleGraph (Lattice d)) := by
        intro a b hab
        exact (mem_edgeSet ω).mp ((sealed_mem_edge_iff h s(a,b)).mp hab.1).1
      exact hGood ⟨fun e he => ((sealed_mem_edge_iff h e).mp he).2,
        (sealedForestEvent_mem_iff.mp h).2,
        fun _ p hp => hω.1 (p.mapLe hle) (hp.mapLe hle)⟩
    rw [hzero μ hμ, hzero ν hν]

private theorem mem_sealed_union {d : ℕ} {S T : Finset (Lattice d)}
    {B C : Finset (Sym2 (Lattice d))} {ω : Configuration d}
    (hS : ω ∈ sealedForestEvent S B) (hT : ω ∈ sealedForestEvent T C) :
    ω ∈ sealedForestEvent (S ∪ T) (B ∪ C) := by
  obtain ⟨hs, hs'⟩ := sealedForestEvent_mem_iff.mp hS
  obtain ⟨ht, ht'⟩ := sealedForestEvent_mem_iff.mp hT
  apply sealedForestEvent_mem_iff.mpr
  refine ⟨?_,?_⟩
  · rw [incidentEdges_union, Finset.coe_union, Set.inter_union_distrib_left,
      hs, ht, Finset.coe_union]
  · intro e he a ha
    exact (Finset.mem_union.mp he).elim
      (fun he => Finset.mem_union_left T (hs' e he a ha))
      (fun he => Finset.mem_union_right S (ht' e he a ha))

private theorem sealedForestEvent_inter {d : ℕ} {S T : Finset (Lattice d)}
    {B C : Finset (Sym2 (Lattice d))}
    (h : (sealedForestEvent S B ∩ sealedForestEvent T C).Nonempty) :
    sealedForestEvent S B ∩ sealedForestEvent T C = sealedForestEvent (S ∪ T) (B ∪ C) := by
  obtain ⟨ζ, hS, hT⟩ := h
  obtain ⟨href, _⟩ := sealedForestEvent_mem_iff.mp (mem_sealed_union hS hT)
  ext ω
  constructor
  · rintro ⟨h₁,h₂⟩
    exact mem_sealed_union h₁ h₂
  · intro hω
    have heq : ω.edgeSet ∩ (↑(incidentEdges (S ∪ T)) : Set (Sym2 (Lattice d))) =
        ζ.edgeSet ∩ (↑(incidentEdges (S ∪ T)) : Set (Sym2 (Lattice d))) :=
      (sealedForestEvent_mem_iff.mp hω).1.trans href.symm
    have aux (R : Finset (Lattice d)) (D : Finset (Sym2 (Lattice d)))
        (hR : R ⊆ S ∪ T) (hD : ζ ∈ sealedForestEvent R D) : ω ∈ sealedForestEvent R D := by
      obtain ⟨hRefR, hIn⟩ := sealedForestEvent_mem_iff.mp hD
      apply sealedForestEvent_mem_iff.mpr
      refine ⟨?_,hIn⟩
      have hsub : (↑(incidentEdges R) : Set (Sym2 (Lattice d))) ⊆
          ↑(incidentEdges (S ∪ T)) := incidentEdges_mono hR
      have hI := Set.inter_eq_right.mpr hsub
      simpa only [Set.inter_assoc,hI,hRefR] using
        congrArg (fun E : Set (Sym2 (Lattice d)) => E ∩ ↑(incidentEdges R)) heq
    exact ⟨aux S B Finset.subset_union_left hS, aux T C Finset.subset_union_right hT⟩

/-- A mask of the sites in infinite trees, paired with the graph of the finite
trees. The mask distinguishes an isolated finite vertex from an infinite one. -/
abbrev FiniteForestData (d : ℕ) := (Lattice d → Bool) × Configuration d

noncomputable def finiteForestData {d : ℕ} (ω : Configuration d) : FiniteForestData d :=
  ⟨fun a => decide (tree ω a).Infinite,
    { Adj := fun a b => ω.Adj a b ∧ (tree ω a).Finite ∧ (tree ω b).Finite
      symm := fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
      loopless := fun a h => ω.loopless a h.1 }⟩

theorem measurable_finiteForestData {d : ℕ} :
    Measurable (@finiteForestData d) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro a
    exact measurable_decide_mem (measurableSet_percolatesAt a)
  · apply measurable_generateFrom
    rintro _ ⟨a,b,rfl⟩
    simpa only [Set.preimage_setOf_eq, finiteForestData, Set.setOf_and] using
      (measurableSet_edge a b).inter
        ((measurableSet_finiteTreeAt a).inter (measurableSet_finiteTreeAt b))

private abbrev Pattern (d : ℕ) := Finset (Lattice d) × Finset (Sym2 (Lattice d))

private noncomputable def sealedCode {d : ℕ} (ω : Configuration d) (c : Pattern d) : Bool :=
  decide (ω ∈ sealedForestEvent c.1 c.2)

private theorem measurable_sealedCode {d : ℕ} : Measurable (@sealedCode d) :=
  measurable_pi_lambda _ fun c => measurable_decide_mem (measurableSet_sealedForestEvent c.1 c.2)

private theorem sealedCode_cylinder {d : ℕ} (F : Finset (Pattern d)) :
    sealedCode ⁻¹' trueCylinder F = ∅ ∨
      ∃ S B, sealedCode ⁻¹' trueCylinder F = sealedForestEvent S B := by
  induction F using Finset.induction_on with
  | empty =>
    right
    refine ⟨∅,∅,?_⟩
    ext ω
    simp [sealedForestEvent, interiorConfigurationEvent]
  | @insert c F hc ih =>
    have he : sealedCode ⁻¹' trueCylinder (insert c F) = sealedForestEvent c.1 c.2 ∩
        (sealedCode ⁻¹' trueCylinder F) := by
      ext ω
      simp [trueCylinder, sealedCode]
    rw [he]
    rcases ih with hempty | ⟨S,B,hSB⟩
    · simp [hempty]
    · rw [hSB]
      rcases (sealedForestEvent c.1 c.2 ∩ sealedForestEvent S B).eq_empty_or_nonempty
        with hz | hpos
      · exact Or.inl hz
      · exact Or.inr ⟨c.1 ∪ S,c.2 ∪ B,sealedForestEvent_inter hpos⟩

private noncomputable def decodeFiniteForest {d : ℕ} (x : Pattern d → Bool) : FiniteForestData d :=
  ⟨fun a => !decide (∃ c, x c = true ∧ a ∈ c.1),
    SimpleGraph.fromEdgeSet {e | ∃ c, x c = true ∧ e ∈ c.2}⟩

private theorem measurable_positive_observations {d : ℕ} (p : Pattern d → Prop) :
    MeasurableSet {x : Pattern d → Bool | ∃ c, x c = true ∧ p c} := by
  have h : {x : Pattern d → Bool | ∃ c, x c = true ∧ p c} =
      ⋃ c : Pattern d, {x | x c = true} ∩ {x | p c} := by
    ext x
    simp
  rw [h]
  apply MeasurableSet.iUnion
  intro c
  have hc : Measurable (fun x : Pattern d → Bool => x c) := measurable_pi_apply c
  exact (hc (measurableSet_singleton true)).inter (MeasurableSet.const _)

private theorem measurable_decodeFiniteForest {d : ℕ} : Measurable (@decodeFiniteForest d) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro a
    apply measurable_to_bool
    change MeasurableSet ((fun x : Pattern d → Bool => (decodeFiniteForest x).1 a) ⁻¹' {true})
    have he : (fun x => (decodeFiniteForest x).1 a) ⁻¹' {true} =
        {x : Pattern d → Bool | ∃ c, x c = true ∧ a ∈ c.1}ᶜ := by
      ext x
      simp [decodeFiniteForest]
    rw [he]
    exact (measurable_positive_observations (fun c : Pattern d => a ∈ c.1)).compl
  · apply measurable_generateFrom
    rintro _ ⟨a,b,rfl⟩
    simpa only [Set.preimage_setOf_eq, decodeFiniteForest, SimpleGraph.fromEdgeSet_adj,
      Set.mem_setOf_eq, Set.setOf_and] using
      (measurable_positive_observations (fun c : Pattern d => s(a,b) ∈ c.2)).inter
        (MeasurableSet.const (a ≠ b))

private theorem finiteAt_of_sealed {d : ℕ} {ω : Configuration d}
    (hω : IsLatticeForest ω) {S : Finset (Lattice d)} {B : Finset (Sym2 (Lattice d))}
    (h : ω ∈ sealedForestEvent S B) {a : Lattice d} (ha : a ∈ S) : (tree ω a).Finite := by
  have hclosed {x y : Lattice d} (hxy : ω.Adj x y) (hx : x ∈ S) : y ∈ S := by
    have he := (sealed_mem_edge_iff h s(x,y)).mpr
      ⟨(mem_edgeSet ω).mpr hxy, mem_incidentEdges.mpr ⟨hω.2 hxy, Or.inl hx⟩⟩
    exact (sealedForestEvent_mem_iff.mp h).2 _ he _ (Sym2.mem_mk_right _ _)
  apply S.finite_toSet.subset
  intro b hb
  obtain ⟨p⟩ := (mem_tree_iff ω b a).mp hb
  clear hb
  induction p with
  | nil => exact ha
  | cons h p ih => exact ih (hclosed h ha)

private theorem sealed_of_finite_tree {d : ℕ} {ω : Configuration d}
    {a : Lattice d} (ha : (tree ω a).Finite) :
    ∃ S B, a ∈ S ∧ ω ∈ sealedForestEvent S B := by
  let S := ha.toFinset
  let B := (incidentEdges S).filter (fun e => e ∈ ω.edgeSet)
  have hclosed {x y : Lattice d} (hxy : ω.Adj x y) (hx : x ∈ S) : y ∈ S :=
    ha.mem_toFinset.mpr ((mem_tree_iff ω y a).mpr
      (((mem_tree_iff ω x a).mp (ha.mem_toFinset.mp hx)).trans hxy.reachable))
  refine ⟨S,B,ha.mem_toFinset.mpr ((mem_tree_iff ω a a).mpr Reachable.rfl), ?_⟩
  apply sealedForestEvent_mem_iff.mpr
  constructor
  · ext e
    simp [B, and_comm]
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨he,hadj⟩ := Finset.mem_filter.mp he
      have hxy : ω.Adj x y := (mem_edgeSet ω).mp hadj
      have hS : x ∈ S ∧ y ∈ S := (mem_incidentEdges.mp he).2.elim
        (fun hx => ⟨hx, hclosed hxy hx⟩) (fun hy => ⟨hclosed hxy.symm hy,hy⟩)
      intro b hb
      rcases Sym2.mem_iff.mp hb with rfl | rfl
      · exact hS.1
      · exact hS.2

/-- Sealed tests detect exactly the finite vertices and the occupied edges
of their components. -/
private theorem decode_sealedCode {d : ℕ} {ω : Configuration d} (hω : IsLatticeForest ω) :
    decodeFiniteForest (sealedCode ω) = finiteForestData ω := by
  apply Prod.ext
  · funext a
    have he : (∃ c : Pattern d, sealedCode ω c = true ∧ a ∈ c.1) ↔ (tree ω a).Finite := by
      constructor
      · rintro ⟨⟨S,B⟩, h, ha⟩
        exact finiteAt_of_sealed hω (of_decide_eq_true h) ha
      · intro ha
        obtain ⟨S,B,ha',hs⟩ := sealed_of_finite_tree ha
        exact ⟨(S,B),decide_eq_true hs,ha'⟩
    change (!decide (∃ c : Pattern d, sealedCode ω c = true ∧ a ∈ c.1)) =
      decide (tree ω a).Infinite
    by_cases h : (tree ω a).Finite <;> simp [he,h,Set.Infinite]
  · apply SimpleGraph.ext
    funext a b
    apply propext
    change (SimpleGraph.fromEdgeSet {e | ∃ c : Pattern d, sealedCode ω c = true ∧ e ∈ c.2}).Adj a b ↔
      ω.Adj a b ∧ (tree ω a).Finite ∧ (tree ω b).Finite
    rw [SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨⟨⟨S,B⟩,hc,he⟩,_⟩
      have h : ω ∈ sealedForestEvent S B := of_decide_eq_true hc
      have hIn := (sealedForestEvent_mem_iff.mp h).2 _ he
      exact ⟨(mem_edgeSet ω).mp ((sealed_mem_edge_iff h _).mp he).1,
        finiteAt_of_sealed hω h (hIn _ (Sym2.mem_mk_left ..)),
        finiteAt_of_sealed hω h (hIn _ (Sym2.mem_mk_right ..))⟩
    · rintro ⟨hab,ha,_⟩
      obtain ⟨S,B,ha',hSeal⟩ := sealed_of_finite_tree ha
      exact ⟨⟨(S,B),decide_eq_true hSeal,(sealed_mem_edge_iff hSeal _).mpr
        ⟨(mem_edgeSet ω).mpr hab,mem_incidentEdges.mpr ⟨hω.2 hab,Or.inl ha'⟩⟩⟩, hab.ne⟩

/-- Any two wired Gibbs laws with the same separated finite-tree
probabilities have the same joint law of the infinite-site mask and
the finite forest. -/
theorem finiteForestData_map_eq_of_delta_eq {d : ℕ} {β : ℝ}
    {μ ν : Measure (Configuration d)} (hμ : IsWiredGibbs β μ) (hν : IsWiredGibbs β ν)
    (hδ : δ μ = δ ν) :
    μ.map finiteForestData = ν.map finiteForestData := by
  letI : IsProbabilityMeasure μ := hμ.2.1
  letI : IsProbabilityMeasure ν := hν.2.1
  have hcode : μ.map sealedCode = ν.map sealedCode := by
    apply measure_eq_of_trueCylinder
    intro F
    rw [Measure.map_apply measurable_sealedCode (measurableSet_trueCylinder F),
      Measure.map_apply measurable_sealedCode (measurableSet_trueCylinder F)]
    rcases sealedCode_cylinder F with he | ⟨S,B,he⟩
    · rw [he, measure_empty, measure_empty]
    · exact he ▸ measure_sealedForestEvent_congr hμ hν hδ S B
  have he (ρ : Measure (Configuration d)) (hρ : IsWiredGibbs β ρ) :
      ρ.map finiteForestData = (ρ.map sealedCode).map decodeFiniteForest := by
    rw [Measure.map_map measurable_decodeFiniteForest measurable_sealedCode]
    apply Measure.map_congr
    exact hρ.2.2.1.mono (fun ω hω => (decode_sealedCode hω).symm)
  rw [he μ hμ, he ν hν, hcode]

end ArborealGas
