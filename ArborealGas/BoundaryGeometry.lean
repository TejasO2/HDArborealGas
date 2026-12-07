import ArborealGas.Torus
import ArborealGas.Marks
import ArborealGas.GibbsSpecification
import ArborealGas.BoundaryWindows

/-!
# Boxes and translation windows for the boundary comparison
-/

namespace ArborealGas

open Filter
open scoped BigOperators Topology Sym2

theorem torusScale_side_tendsto_atTop (scale : TorusScale) :
    Tendsto scale.side atTop atTop := by
  have hL : 1 < scale.L := by have := scale.three_le; omega
  have hpow : Tendsto (fun n : ℕ => scale.L ^ n) atTop atTop :=
    Nat.tendsto_pow_atTop_atTop_of_one_lt hL
  exact hpow.comp (tendsto_add_atTop_nat 1)

private theorem box_ratio_tendsto_one (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (d r : ℕ) :
    Tendsto (fun n => (((m n - r) ^ d : ℕ) : ℝ) / ((m n ^ d : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hmco : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hratio : Tendsto (fun n => 1 - (r : ℝ) / (m n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n => (m n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hmco
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hinv.const_mul (r : ℝ))
  refine (by simpa using hratio.pow d : Tendsto
    (fun n => (1 - (r : ℝ) / (m n : ℝ)) ^ d) atTop (𝓝 1)).congr' ?_
  filter_upwards [hm.eventually_ge_atTop (max 1 r)] with n hn
  have hm0 : (m n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ((show 1 ≤ m n from (le_max_left _ _).trans hn)))
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub ((le_max_right _ _).trans hn), ← div_pow]
  congr 1
  field_simp

/-- The boundary-to-volume ratio vanishes along any diverging side lengths. -/
theorem boxBoundary_fraction_tendsto_zero (d : ℕ) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => ((boxBoundary d (m n)).card : ℝ) / (boxSites d (m n)).card)
      atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (box_ratio_tendsto_one m hm d 2)
  refine (by simpa using h : Tendsto
    (fun n => 1 - (((m n - 2) ^ d : ℕ) : ℝ) / ((m n ^ d : ℕ) : ℝ)) atTop (𝓝 0)).congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1] with n hn
  have hn' : m n ≠ 0 := by omega
  have hn0 : ((m n ^ d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast pow_ne_zero d hn'
  have hle : (m n - 2) ^ d ≤ m n ^ d := Nat.pow_le_pow_left (Nat.sub_le _ _) d
  rw [card_boxBoundary, card_boxSites, Nat.cast_sub hle, sub_div, div_self hn0]

/-- Normalizing by a window trimmed by a fixed number of layers does not
affect the vanishing boundary error. -/
theorem boxBoundary_trimmed_fraction_tendsto_zero (d r : ℕ) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => ((boxBoundary d (m n)).card : ℝ) / (trimmedBox d (m n) r).card)
      atTop (𝓝 0) := by
  have hr : Tendsto (fun n => ((trimmedBox d (m n) r).card : ℝ) / (boxSites d (m n)).card)
      atTop (𝓝 1) := by simpa using box_ratio_tendsto_one m hm d (2 * (r + 1))
  have hb := (boxBoundary_fraction_tendsto_zero d m hm).div hr one_ne_zero
  simp only [zero_div] at hb
  refine hb.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1] with n hn
  have hvol : ((boxSites d (m n)).card : ℝ) ≠ 0 := by
    rw [card_boxSites]
    exact_mod_cast (pow_ne_zero d (by omega : m n ≠ 0))
  exact div_div_div_cancel_right₀ hvol _ _

/-- The internal nearest-neighbour edge labels of the box. -/
noncomputable def boxEdges (d m : ℕ) : Finset (Sym2 (Lattice d)) := by
  classical
  exact ((boxSites d m ×ˢ boxSites d m).filter
    fun p => nearestNeighbour p.1 p.2).image (fun p => s(p.1, p.2))

theorem mem_boxEdges {d m : ℕ} {a b : Lattice d} :
    s(a, b) ∈ boxEdges d m ↔ a ∈ boxSites d m ∧ b ∈ boxSites d m ∧ nearestNeighbour a b := by
  classical
  rw [boxEdges, Finset.mem_image]
  constructor
  · rintro ⟨⟨u,v⟩, huv, heq⟩
    obtain ⟨huv, hn⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    rw [Sym2.mk_eq_mk_iff] at heq
    simp only [Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hu,hv,hn⟩
    · obtain ⟨i, hi, h⟩ := hn
      exact ⟨hv, hu, i, by rw [← neg_sub (u i) (v i), Int.natAbs_neg]; exact hi,
        fun j hj => (h j hj).symm⟩
  · rintro ⟨ha,hb,hab⟩
    exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩, rfl⟩

theorem nearestNeighbour_mem_boxSites_of_mem_boxInterior {d m : ℕ} {a b : Lattice d}
    (ha : a ∈ boxInterior d m) (hab : nearestNeighbour a b) : b ∈ boxSites d m := by
  obtain ⟨i, hi, hij⟩ := hab
  apply mem_integerBox.mpr
  intro j
  have ha' := mem_integerBox.mp ha j
  by_cases hij' : j = i
  · subst j
    rw [Int.natAbs_eq_iff] at hi
    omega
  · have := hij j hij'
    omega

/-- Every exterior tree touching a strictly interior vertex is a singleton
in a lattice configuration. This prevents the random boundary quotient
from identifying interior labels. -/
theorem exterior_tree_eq_singleton_of_mem_boxInterior {d m : ℕ} {ω : Configuration d}
    (hω : IsLatticeForest ω) {a : Lattice d} (ha : a ∈ boxInterior d m) :
    tree (exteriorConfiguration (boxEdges d m) ω) a = {a} := by
  have ha' := boxInterior_subset_boxSites d m ha
  have hno : ∀ b, ¬ (exteriorConfiguration (boxEdges d m) ω).Adj a b := by
    intro b ⟨hab, hdel⟩
    have hn := hω.2 hab
    exact hdel ((SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨mem_boxEdges.mpr ⟨ha', nearestNeighbour_mem_boxSites_of_mem_boxInterior ha hn, hn⟩,
        ω.ne_of_adj hab⟩)
  ext b
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hb
    have h := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hb
    rw [SimpleGraph.ConnectedComponent.eq] at h
    obtain ⟨p⟩ := h.symm
    cases p with
    | nil => rfl
    | cons hadj p => exact (hno _ hadj).elim
  · rintro rfl
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl

theorem wiredExteriorClass_of_mem_boxInterior {d m : ℕ} {ω : Configuration d}
    (hω : IsLatticeForest ω) {a : Lattice d} (ha : a ∈ boxInterior d m) :
    wiredExteriorClass (boxEdges d m) ω a = some {a} := by
  simp [wiredExteriorClass, exterior_tree_eq_singleton_of_mem_boxInterior hω ha]

theorem wiredExteriorClass_eq_iff_of_mem_boxInterior {d m : ℕ} {ω : Configuration d}
    (hω : IsLatticeForest ω) {a b : Lattice d} (ha : a ∈ boxInterior d m) :
    wiredExteriorClass (boxEdges d m) ω a = wiredExteriorClass (boxEdges d m) ω b ↔ a = b := by
  rw [wiredExteriorClass_eq_iff, exterior_tree_eq_singleton_of_mem_boxInterior hω ha]
  constructor
  · rintro (htree | hinf)
    · have hb : b ∈ tree (exteriorConfiguration (boxEdges d m) ω) b :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
      rwa [← htree, Set.mem_singleton_iff, eq_comm] at hb
    · exact ((Set.finite_singleton a).not_infinite hinf.1).elim
  · rintro rfl
    exact Or.inl (exterior_tree_eq_singleton_of_mem_boxInterior hω ha).symm

/-- Canonical representatives of a torus vertex in the fundamental cube. -/
def torusRepresentative (scale : TorusScale) {d : ℕ} (n : ℕ) (x : TorusSite scale d n) :
    Lattice d :=
  fun i => (x i).val

theorem torusRepresentative_mem_boxSites (scale : TorusScale) {d : ℕ} (n : ℕ)
    (x : TorusSite scale d n) : torusRepresentative scale n x ∈ boxSites d (scale.side n) := by
  apply mem_integerBox.mpr
  intro i
  have hi := ZMod.val_lt (x i)
  change (0 : ℤ) ≤ ((x i).val : ℤ) ∧ ((x i).val : ℤ) ≤ ((scale.side n : ℕ) : ℤ) - 1
  omega

private theorem intCast_inj_in_range {m : ℕ} [NeZero m] {x y : ℤ}
    (hxl : 0 ≤ x) (hxr : x < m) (hyl : 0 ≤ y) (hyr : y < m)
    (hxy : (x : ZMod m) = (y : ZMod m)) : x = y := by
  have hv := congrArg (fun x : ZMod m => (x.val : ℤ)) hxy
  change (((x : ZMod m).val : ℕ) : ℤ) = (((y : ZMod m).val : ℕ) : ℤ) at hv
  rw [ZMod.val_intCast, ZMod.val_intCast, Int.emod_eq_of_lt hxl hxr,
    Int.emod_eq_of_lt hyl hyr] at hv
  exact hv

theorem torusRepresentative_site_of_mem (scale : TorusScale) {d : ℕ} (n : ℕ)
    {x : Lattice d} (hx : x ∈ boxSites d (scale.side n)) :
    torusRepresentative scale n (torusSite scale n x) = x := by
  ext i
  have hi := mem_integerBox.mp hx i
  change (((x i : ZMod (scale.side n)).val : ℕ) : ℤ) = x i
  exact (ZMod.val_intCast _).trans (Int.emod_eq_of_lt hi.1 (by omega))

theorem torusSite_representative (scale : TorusScale) {d : ℕ} (n : ℕ)
    (x : TorusSite scale d n) : torusSite scale n (torusRepresentative scale n x) = x := by
  ext i
  simp [torusSite, torusRepresentative]

/-- The torus quotient is bijective on the coordinates in its fundamental cube. -/
def fundamentalBoxEquiv (scale : TorusScale) (d n : ℕ) :
    {x : Lattice d // x ∈ boxSites d (scale.side n)} ≃ TorusSite scale d n where
  toFun x := torusSite scale n x
  invFun x := ⟨torusRepresentative scale n x, torusRepresentative_mem_boxSites scale n x⟩
  left_inv x := Subtype.ext (torusRepresentative_site_of_mem scale n x.property)
  right_inv := torusSite_representative scale n

theorem torusSite_injOn_boxSites (scale : TorusScale) {d : ℕ} (n : ℕ) :
    Set.InjOn (torusSite scale (d := d) n) (↑(boxSites d (scale.side n))) := by
  intro x hx y hy hxy
  rw [← torusRepresentative_site_of_mem scale n hx,
    ← torusRepresentative_site_of_mem scale n hy, hxy]

/-- A torus edge incident to an inner-box site cannot cross the seam. -/
theorem torus_adj_iff_of_mem_boxInterior (scale : TorusScale) {d : ℕ} (n : ℕ)
    {a b : Lattice d} (ha : a ∈ boxInterior d (scale.side n))
    (hb : b ∈ boxSites d (scale.side n)) :
    (torusGraph scale d n).Adj (torusSite scale n a) (torusSite scale n b) ↔
      nearestNeighbour a b := by
  constructor
  · rintro ⟨_, i, hi, hrest⟩
    have hai := mem_integerBox.mp ha i
    have hbi := mem_integerBox.mp hb i
    refine ⟨i, ?_, ?_⟩
    · rcases hi with hi | hi
      · change (a i : ZMod (scale.side n)) - (b i : ZMod (scale.side n)) = 1 at hi
        have hcast : ((a i - 1 : ℤ) : ZMod (scale.side n)) = (b i : ZMod (scale.side n)) := by
          push_cast
          rw [sub_eq_iff_eq_add]
          simpa [add_comm] using (sub_eq_iff_eq_add.mp hi)
        have hsub : a i - 1 = b i :=
          intCast_inj_in_range (by omega) (by omega) hbi.1 (by omega) hcast
        rw [Int.natAbs_eq_iff]
        omega
      · change (b i : ZMod (scale.side n)) - (a i : ZMod (scale.side n)) = 1 at hi
        have hcast : ((a i + 1 : ℤ) : ZMod (scale.side n)) = (b i : ZMod (scale.side n)) := by
          push_cast
          simpa [add_comm] using (sub_eq_iff_eq_add.mp hi).symm
        have hadd : a i + 1 = b i :=
          intCast_inj_in_range (by omega) (by omega) hbi.1 (by omega) hcast
        rw [Int.natAbs_eq_iff]
        omega
    · intro j hj
      have haj := mem_integerBox.mp ha j
      have hbj := mem_integerBox.mp hb j
      exact intCast_inj_in_range (by omega) (by omega) hbj.1 (by omega) (hrest j hj)
  · rintro ⟨i, hi, hrest⟩
    refine ⟨?_, i, ?_, fun j hj => by simp [torusSite, hrest j hj]⟩
    · intro eq
      have he := torusSite_injOn_boxSites scale n (boxInterior_subset_boxSites d _ ha) hb eq
      rw [he, sub_self] at hi
      omega
    · rcases Int.natAbs_eq_iff.mp hi with hi | hi
      · left
        change (a i : ZMod (scale.side n)) - (b i : ZMod (scale.side n)) = 1
        rw [← Int.cast_sub, hi]
        norm_num
      · right
        change (b i : ZMod (scale.side n)) - (a i : ZMod (scale.side n)) = 1
        rw [← Int.cast_sub, show b i - a i = 1 by omega, Int.cast_one]

end ArborealGas
