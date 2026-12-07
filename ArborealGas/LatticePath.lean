import ArborealGas.Forest

namespace ArborealGas

def latticeGraph (d : ℕ) : SimpleGraph (Lattice d) where
  Adj := nearestNeighbour
  symm := by
    intro a b h
    obtain ⟨i, hi, heq⟩ := h
    exact ⟨i, by rw [← neg_sub, Int.natAbs_neg]; exact hi, fun j hj => (heq j hj).symm⟩
  loopless := by
    intro a h
    obtain ⟨i, hi, _⟩ := h
    simp at hi

abbrev LatticePath (d : ℕ) (a b : Lattice d) :=
  {p : (latticeGraph d).Walk a b // p.IsPath}

noncomputable def pathSites {d : ℕ} {a b : Lattice d}
    (p : LatticePath d a b) : Finset (Lattice d) := p.1.support.toFinset

noncomputable def pathWeight {d : ℕ} {a b : Lattice d}
    (β : ℝ) (p : LatticePath d a b) : ℝ := β ^ p.1.length

end ArborealGas
