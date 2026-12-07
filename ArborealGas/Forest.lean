import Mathlib

/-!
# Events for the arboreal gas on the lattice

The sample space records actual lattice edges. The augmentation used in the Gibbs
specification is auxiliary and does not enter the definition of an infinite tree.
-/

namespace ArborealGas

open MeasureTheory

/-- The integer lattice, with its additive group structure. -/
abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- The space of occupied graphs. Nearest-neighbour support and acyclicity can be
imposed almost surely on a measure on this space. -/
def Configuration (d : ℕ) := SimpleGraph (Lattice d)

instance (d : ℕ) : MeasurableSpace (Configuration d) :=
  .generateFrom {s | ∃ a b : Lattice d, s = {ω : Configuration d | ω.Adj a b}}

/-- Coordinate-nearest-neighbour adjacency. -/
def nearestNeighbour {d : ℕ} (a b : Lattice d) : Prop :=
  ∃ i : Fin d, (a i - b i).natAbs = 1 ∧ ∀ j, j ≠ i → a j = b j

def IsLatticeForest {d : ℕ} (ω : Configuration d) : Prop :=
  ω.IsAcyclic ∧ ∀ ⦃a b⦄, ω.Adj a b → nearestNeighbour a b

/-- The set of vertices reachable from a site by occupied edges. -/
def tree {d : ℕ} (ω : Configuration d) (a : Lattice d) : Set (Lattice d) :=
  (ω.connectedComponentMk a).supp

def percolatesAt {d : ℕ} (a : Lattice d) : Set (Configuration d) :=
  {ω | (tree ω a).Infinite}

/-- This set counts physical infinite components once each. -/
def infiniteTrees {d : ℕ} (ω : Configuration d) : Set (Set (Lattice d)) :=
  {T | ∃ a, T = tree ω a ∧ T.Infinite}

def infiniteTreeEvent (d : ℕ) : Set (Configuration d) :=
  {ω | (infiniteTrees ω).Infinite}

def separatedFinite {d : ℕ} (S : Finset (Lattice d)) : Set (Configuration d) :=
  {ω | (∀ i ∈ S, (tree ω i).Finite) ∧ (↑S : Set (Lattice d)).InjOn (tree ω)}

def sameFinite {d : ℕ} (a b : Lattice d) : Set (Configuration d) :=
  {ω | tree ω a = tree ω b ∧ (tree ω a).Finite}

def sameInfinite {d : ℕ} (a b : Lattice d) : Set (Configuration d) :=
  {ω | tree ω a = tree ω b ∧ (tree ω a).Infinite}

def twoFinite {d : ℕ} (a u v b : Lattice d) : Set (Configuration d) :=
  sameFinite a u ∩ sameFinite v b ∩ {ω | tree ω a ≠ tree ω b}

noncomputable def δ {d : ℕ} (μ : Measure (Configuration d)) (S : Finset (Lattice d)) : ℝ :=
  μ.real (separatedFinite S)

noncomputable def finiteTwoPoint {d : ℕ} (μ : Measure (Configuration d)) (a b : Lattice d) : ℝ :=
  μ.real (sameFinite a b)

noncomputable def infiniteTwoPoint {d : ℕ} (μ : Measure (Configuration d)) (a b : Lattice d) : ℝ :=
  μ.real (sameInfinite a b)

theorem separatedFinite_singleton {d : ℕ} (a : Lattice d) :
    separatedFinite {a} = (percolatesAt a)ᶜ := by
  ext ω
  simp [separatedFinite, percolatesAt, Set.Infinite]

theorem density_identity {d : ℕ} (μ : Measure (Configuration d)) [IsProbabilityMeasure μ]
    (hMeasurable : MeasurableSet (percolatesAt (0 : Lattice d))) :
    δ μ {0} = 1 - μ.real (percolatesAt (0 : Lattice d)) := by
  unfold δ
  rw [separatedFinite_singleton, measureReal_compl hMeasurable, measureReal_univ_eq_one]

theorem infiniteTwoPoint_le_one {d : ℕ} (μ : Measure (Configuration d)) [IsProbabilityMeasure μ]
    (a b : Lattice d) : infiniteTwoPoint μ a b ≤ 1 := by
  simpa [infiniteTwoPoint] using
    (measureReal_mono (μ := μ) (Set.subset_univ (sameInfinite a b)))

theorem positive_density_excludes_zero {d : ℕ} (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ] (h : 0 < μ.real (percolatesAt (0 : Lattice d))) :
    ¬ (∀ᵐ ω ∂μ, infiniteTrees ω = ∅) := by
  intro hEmpty
  have hSubset : percolatesAt (0 : Lattice d) ⊆ {ω | ¬ infiniteTrees ω = ∅} := by
    intro ω hω h0
    have hm : tree ω 0 ∈ infiniteTrees ω := ⟨0, rfl, hω⟩
    simp [h0] at hm
  exact h.ne' (measureReal_mono_null hSubset (by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp hEmpty))

end ArborealGas
