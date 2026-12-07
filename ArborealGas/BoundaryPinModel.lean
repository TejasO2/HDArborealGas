import ArborealGas.BoundaryEdgeCounting

/-! # Original labels of the boundary pin models -/

namespace ArborealGas

open scoped Sym2

abbrev BoxGhostLabel (d : ℕ) := Sym2 (Lattice d) ⊕ Lattice d

/-- The left summand records a bulk edge and the right summand a site mark. -/
def boxGhostCandidates {d : ℕ} (bulk : Finset (Sym2 (Lattice d))) (m : ℕ) :
    Finset (BoxGhostLabel d) :=
  bulk.disjSum (boxSites d m)

@[simp] theorem bulk_mem_boxGhostCandidates {d m : ℕ} {bulk : Finset (Sym2 (Lattice d))}
    (e : Sym2 (Lattice d)) : Sum.inl e ∈ boxGhostCandidates bulk m ↔ e ∈ bulk := by
  simp [boxGhostCandidates, Finset.mem_disjSum]

@[simp] theorem mark_mem_boxGhostCandidates {d m : ℕ} {bulk : Finset (Sym2 (Lattice d))}
    (a : Lattice d) : Sum.inr a ∈ boxGhostCandidates bulk m ↔ a ∈ boxSites d m := by
  simp [boxGhostCandidates, Finset.mem_disjSum]

/-- Distinct original site labels give distinct ghost-edge labels even
when their endpoints are identified by the boundary condition. -/
def boxGhostEndpoint {d : ℕ} {W : Type*} (cls : Lattice d → W) :
    BoxGhostLabel d → Sym2 (Option W)
  | Sum.inl e => e.map (some ∘ cls)
  | Sum.inr a => s(none, some (cls a))

/-- Endpoints on the common candidate multigraph, with all boundary sites
and the ghost identified. -/
def boxCoreEndpoint {d : ℕ} (m : ℕ) : BoxGhostLabel d → Sym2 (Option (Lattice d))
  | Sum.inl e => e.map (boxCollapse d m)
  | Sum.inr a => s(none, boxCollapse d m a)

/-- Keep nonloop labels, allowing parallel edges on the core. -/
noncomputable def boxGhostCore {d : ℕ} (bulk : Finset (Sym2 (Lattice d))) (m : ℕ) :
    Finset (BoxGhostLabel d) :=
  (boxGhostCandidates bulk m).filter (fun e => ¬ (boxCoreEndpoint m e).IsDiag)

theorem boxGhostCore_subset_candidates {d m : ℕ} (bulk : Finset (Sym2 (Lattice d))) :
    boxGhostCore bulk m ⊆ boxGhostCandidates bulk m :=
  Finset.filter_subset _ _

theorem mark_mem_boxGhostCore {d m : ℕ} {bulk : Finset (Sym2 (Lattice d))}
    (a : Lattice d) : Sum.inr a ∈ boxGhostCore bulk m ↔ a ∈ boxInterior d m := by
  rw [boxGhostCore, Finset.mem_filter, mark_mem_boxGhostCandidates]
  change a ∈ boxSites d m ∧ ¬ (s(none, boxCollapse d m a)).IsDiag ↔ _
  rw [Sym2.mk_isDiag_iff]
  simpa [ne_comm, boxCollapse_ne_none] using
    (and_iff_right_of_imp (fun ha => boxInterior_subset_boxSites d m ha :
      a ∈ boxInterior d m → a ∈ boxSites d m))

theorem boxGhostCore_eq_torus (scale : TorusScale) (d n : ℕ) :
    boxGhostCore (boxEdges d (scale.side n)) (scale.side n) =
      boxGhostCore (torusBoxEdges scale d n) (scale.side n) := by
  ext e
  cases e with
  | inl e =>
    have he := Finset.ext_iff.mp (surviving_boxEdges_eq_torusBoxEdges scale d n) e
    simpa [boxGhostCore, boxCoreEndpoint] using he
  | inr a => simp [mark_mem_boxGhostCore]

/-- The boundary vertices of the wired quotient, after adjoining the ghost. -/
noncomputable def boxBoundaryVertices {d : ℕ} {W : Type*} (m : ℕ) (cls : Lattice d → W) :
    Finset (Option W) := by
  classical
  exact (boxBoundary d m).image (some ∘ cls)

@[simp] theorem none_not_mem_boxBoundaryVertices {d : ℕ} {W : Type*} (m : ℕ)
    (cls : Lattice d → W) : none ∉ boxBoundaryVertices m cls := by
  classical
  simp [boxBoundaryVertices, Finset.mem_image]

/-- A representative label for each boundary class. The default value is
never used for a class reached by a boundary site. -/
noncomputable def boxPinLabel {d : ℕ} {W : Type*} (m : ℕ) (cls : Lattice d → W)
    (v : Option W) : BoxGhostLabel d := by
  classical
  exact Sum.inr (if h : ∃ a ∈ boxBoundary d m, some (cls a) = v then h.choose else 0)

theorem boxPinLabel_spec {d m : ℕ} {W : Type*} {cls : Lattice d → W}
    {v : Option W} (hv : v ∈ boxBoundaryVertices m cls) :
    ∃ a ∈ boxBoundary d m, boxPinLabel m cls v = Sum.inr a ∧ some (cls a) = v := by
  classical
  have h : ∃ a ∈ boxBoundary d m, some (cls a) = v := Finset.mem_image.mp hv
  exact ⟨h.choose, h.choose_spec.1, by simp [boxPinLabel, h], h.choose_spec.2⟩

/-- One occupied ghost edge per boundary class. -/
noncomputable def boxPinLabels {d : ℕ} {W : Type*} (m : ℕ) (cls : Lattice d → W) :
    Finset (BoxGhostLabel d) :=
  (boxBoundaryVertices m cls).image (boxPinLabel m cls)

theorem boxPinLabels_subset_candidates {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) : boxPinLabels m cls ⊆ boxGhostCandidates bulk m := by
  intro e he
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a, ha, hp, _⟩ := boxPinLabel_spec hv
  rw [hp, mark_mem_boxGhostCandidates]
  exact (Finset.mem_sdiff.mp ha).1

theorem boxPinLabels_disjoint_core {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) : Disjoint (boxPinLabels m cls) (boxGhostCore bulk m) := by
  apply Finset.disjoint_left.mpr
  intro e he hc
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a, ha, hp, _⟩ := boxPinLabel_spec hv
  rw [hp, mark_mem_boxGhostCore] at hc
  exact (Finset.mem_sdiff.mp ha).2 hc

theorem card_boxPinLabels_le_boundary {d m : ℕ} {W : Type*} (cls : Lattice d → W) :
    (boxPinLabels m cls).card ≤ (boxBoundary d m).card := by
  classical
  exact Finset.card_image_le.trans Finset.card_image_le

end ArborealGas
