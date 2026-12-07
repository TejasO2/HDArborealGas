import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval

/-! # Fundamental cubes and translation windows -/

namespace ArborealGas

/-- The integer cube with the same inclusive endpoints in each coordinate. -/
def integerBox (d : ℕ) (lo hi : ℤ) : Finset ((Fin d → ℤ)) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc lo hi)

theorem mem_integerBox {d : ℕ} {lo hi : ℤ} {x : (Fin d → ℤ)} :
    x ∈ integerBox d lo hi ↔ ∀ i, lo ≤ x i ∧ x i ≤ hi := by
  simp [integerBox, Fintype.mem_piFinset]

theorem card_integerBox (d : ℕ) (lo hi : ℤ) :
    (integerBox d lo hi).card = (hi + 1 - lo).toNat ^ d := by
  rw [integerBox, Fintype.card_piFinset_const, Int.card_Icc]

/-- A fundamental cube of side length m, based at the origin. -/
def boxSites (d m : ℕ) : Finset ((Fin d → ℤ)) :=
  integerBox d 0 (m - 1 : ℤ)

/-- Remove the outermost layer of sites. -/
def boxInterior (d m : ℕ) : Finset ((Fin d → ℤ)) :=
  integerBox d 1 (m - 2 : ℤ)

def boxBoundary (d m : ℕ) : Finset ((Fin d → ℤ)) :=
  boxSites d m \ boxInterior d m

theorem boxInterior_subset_boxSites (d m : ℕ) :
    boxInterior d m ⊆ boxSites d m := by
  intro x hx
  refine mem_integerBox.mpr fun i => ?_
  have h := mem_integerBox.mp hx i
  omega

@[simp]
theorem card_boxSites (d m : ℕ) : (boxSites d m).card = m ^ d := by
  unfold boxSites
  rw [card_integerBox]
  congr 1
  omega

@[simp]
theorem card_boxInterior (d m : ℕ) : (boxInterior d m).card = (m - 2) ^ d := by
  unfold boxInterior
  rw [card_integerBox]
  congr 1
  omega

@[simp]
theorem card_boxBoundary (d m : ℕ) :
    (boxBoundary d m).card = m ^ d - (m - 2) ^ d := by
  rw [boxBoundary, Finset.card_sdiff (boxInterior_subset_boxSites d m),
    card_boxSites, card_boxInterior]

/-- A common translation window for all tests in a fixed bounded
footprint, including the support of the inhomogeneous field. -/
def trimmedBox (d m r : ℕ) : Finset ((Fin d → ℤ)) :=
  integerBox d (r + 1 : ℤ) (m - r - 2 : ℤ)

@[simp]
theorem card_trimmedBox (d m r : ℕ) :
    (trimmedBox d m r).card = (m - 2 * (r + 1)) ^ d := by
  unfold trimmedBox
  rw [card_integerBox]
  congr 1
  omega

theorem translatedPattern_subset_boxInterior {d m r : ℕ} {a : (Fin d → ℤ)}
    {T : Finset ((Fin d → ℤ))} (ha : a ∈ trimmedBox d m r)
    (hT : T ⊆ integerBox d (-r : ℤ) r) :
    T.image (fun u => a + u) ⊆ boxInterior d m := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  apply mem_integerBox.mpr
  intro i
  have ha' := mem_integerBox.mp ha i
  have hu' := mem_integerBox.mp (hT hu) i
  change 1 ≤ a i + u i ∧ a i + u i ≤ (m : ℤ) - 2
  omega

theorem exists_radius_superset {d : ℕ} (T : Finset ((Fin d → ℤ))) :
    ∃ r : ℕ, T ⊆ integerBox d (-r : ℤ) r := by
  let R (x : Fin d → ℤ) : ℕ := Finset.univ.sup (fun i => (x i).natAbs)
  have hR (x : Fin d → ℤ) (i : Fin d) : (x i).natAbs ≤ R x :=
    Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
  refine ⟨T.sup R, fun x hx => mem_integerBox.mpr fun i => ?_⟩
  have hi : (x i).natAbs ≤ T.sup R := (hR x i).trans (Finset.le_sup hx)
  omega

end ArborealGas
