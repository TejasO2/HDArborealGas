import ArborealGas.BoundaryGeometry

/-! # The labelled graph after all boundary vertices are collapsed -/

namespace ArborealGas

open scoped Sym2

/-- The common collapse sends strictly interior sites to themselves and all
other sites to the ghost. -/
def boxCollapse (d m : ℕ) (x : Lattice d) : Option (Lattice d) :=
  if x ∈ boxInterior d m then some x else none

@[simp] theorem boxCollapse_ne_none {d m : ℕ} (x : Lattice d) :
    boxCollapse d m x ≠ none ↔ x ∈ boxInterior d m := by
  by_cases h : x ∈ boxInterior d m <;> simp [boxCollapse, h]

/-- The same collapse on classes of the wired exterior. Strictly interior
classes are singletons, with no other original label in the class. -/
noncomputable def wiredClassCollapse (d m : ℕ) (c : Option (Set (Lattice d))) :
    Option (Lattice d) := by
  classical
  exact if h : ∃ x ∈ boxInterior d m, c = some {x} then some h.choose else none

theorem wiredClassCollapse_image {d m : ℕ} {ω : Configuration d} (hω : IsLatticeForest ω)
    (x : Lattice d) :
    wiredClassCollapse d m (wiredExteriorClass (boxEdges d m) ω x) = boxCollapse d m x := by
  classical
  by_cases hx : x ∈ boxInterior d m
  · have h : ∃ y ∈ boxInterior d m, wiredExteriorClass (boxEdges d m) ω x = some {y} :=
      ⟨x, hx, wiredExteriorClass_of_mem_boxInterior hω hx⟩
    simp only [wiredClassCollapse, dif_pos h, boxCollapse, if_pos hx, Option.some.injEq]
    have he := (wiredExteriorClass_of_mem_boxInterior hω h.choose_spec.1).trans h.choose_spec.2.symm
    exact (wiredExteriorClass_eq_iff_of_mem_boxInterior hω h.choose_spec.1).mp he
  · have h : ¬ ∃ y ∈ boxInterior d m, wiredExteriorClass (boxEdges d m) ω x = some {y} := by
      rintro ⟨y, hy, he⟩
      have he' := (wiredExteriorClass_of_mem_boxInterior hω hy).trans he.symm
      have hxy := (wiredExteriorClass_eq_iff_of_mem_boxInterior hω hy).mp he'
      exact hx (hxy ▸ hy)
    simp [wiredClassCollapse, h, boxCollapse, hx]

/-- Torus edges labelled by their pair of canonical integer representatives. -/
noncomputable def torusBoxEdges (scale : TorusScale) (d n : ℕ) :
    Finset (Sym2 (Lattice d)) := by
  classical
  let V := boxSites d (scale.side n)
  exact ((V ×ˢ V).filter fun p =>
    (torusGraph scale d n).Adj (torusSite scale n p.1) (torusSite scale n p.2)).image
      (fun p => s(p.1, p.2))

theorem mem_torusBoxEdges (scale : TorusScale) {d : ℕ} (n : ℕ) {a b : Lattice d} :
    s(a,b) ∈ torusBoxEdges scale d n ↔
      a ∈ boxSites d (scale.side n) ∧ b ∈ boxSites d (scale.side n) ∧
        (torusGraph scale d n).Adj (torusSite scale n a) (torusSite scale n b) := by
  classical
  rw [torusBoxEdges, Finset.mem_image]
  constructor
  · rintro ⟨⟨u,v⟩, huv, he⟩
    obtain ⟨huv, hadj⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    rw [Sym2.mk_eq_mk_iff] at he
    simp only [Prod.mk.injEq, Prod.swap_prod_mk] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hu,hv,hadj⟩
    · exact ⟨hv,hu,(torusGraph scale d n).symm hadj⟩
  · rintro ⟨ha,hb,hab⟩
    exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩, rfl⟩

private theorem nearestNeighbour_symm_core {d : ℕ} {a b : Lattice d}
    (h : nearestNeighbour a b) : nearestNeighbour b a := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, by rw [← neg_sub (a i) (b i), Int.natAbs_neg]; exact hi,
    fun j hj => (h j hj).symm⟩

/-- The torus and box share every nonloop bulk edge label after collapse.
This equality is on original labels, so parallel edges remain separate. -/
theorem surviving_boxEdges_eq_torusBoxEdges (scale : TorusScale) (d n : ℕ) :
    ((boxEdges d (scale.side n)).filter fun e =>
      ¬ (e.map (boxCollapse d (scale.side n))).IsDiag) =
    ((torusBoxEdges scale d n).filter fun e =>
      ¬ (e.map (boxCollapse d (scale.side n))).IsDiag) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    have hmap : ¬ (Sym2.map (boxCollapse d (scale.side n)) s(a,b)).IsDiag ↔
        boxCollapse d (scale.side n) a ≠ boxCollapse d (scale.side n) b :=
      not_congr (Sym2.isDiag_iff_proj_eq _)
    simp only [Finset.mem_filter, mem_boxEdges, mem_torusBoxEdges, hmap]
    constructor <;> rintro ⟨⟨ha,hb,hadj⟩,hne⟩ <;> refine ⟨⟨ha,hb,?_⟩,hne⟩
    · by_cases hai : a ∈ boxInterior d (scale.side n)
      · exact (torus_adj_iff_of_mem_boxInterior scale n hai hb).mpr hadj
      · have hbi : b ∈ boxInterior d (scale.side n) := by
          by_cases hb' : b ∈ boxInterior d (scale.side n)
          · exact hb'
          · exact (hne (by simp [boxCollapse, hai, hb'])).elim
        exact (torusGraph scale d n).symm
          ((torus_adj_iff_of_mem_boxInterior scale n hbi ha).mpr (nearestNeighbour_symm_core hadj))
    · by_cases hai : a ∈ boxInterior d (scale.side n)
      · exact (torus_adj_iff_of_mem_boxInterior scale n hai hb).mp hadj
      · have hbi : b ∈ boxInterior d (scale.side n) := by
          by_cases hb' : b ∈ boxInterior d (scale.side n)
          · exact hb'
          · exact (hne (by simp [boxCollapse, hai, hb'])).elim
        exact nearestNeighbour_symm_core
          ((torus_adj_iff_of_mem_boxInterior scale n hbi ha).mp ((torusGraph scale d n).symm hadj))

end ArborealGas
