import ArborealGas.Counting

/-!
# Finite samples from the lattice

An ordered pair of sites is determined by its first site and displacement.
Thus any fixed finite set of displacements accounts for a vanishing fraction
of ordered pairs when the sample size grows. For this counting argument a
line of sites is sufficient.
-/

namespace ArborealGas

/-- For each first site, there is at most one possible second site with a
specified difference. -/
theorem nearFraction_sub_le {G : Type*} [AddGroup G] (box : Finset G)
    (hbox : box.Nonempty) (F : Finset G) :
    nearFraction box (fun a b => b - a ∈ F) ≤ (F.card : ℝ) / (box.card : ℝ) := by
  classical
  have hcount :
      ((box.product box).filter fun p => p.2 - p.1 ∈ F).card ≤ (box.product F).card := by
    refine Finset.card_le_card_of_injOn (fun p : G × G => (p.1, p.2 - p.1)) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp'.1).1, hp'.2⟩
    · intro p _ q _ heq
      have hfirst := congrArg Prod.fst heq
      have hsecond := congrArg Prod.snd heq
      change p.1 = q.1 at hfirst
      change p.2 - p.1 = q.2 - q.1 at hsecond
      rw [← hfirst] at hsecond
      exact Prod.ext hfirst (sub_left_inj.mp hsecond)
  unfold nearFraction
  have hcardProduct (s t : Finset G) : (s.product t).card = s.card * t.card :=
    Finset.card_product s t
  rw [hcardProduct] at hcount ⊢
  have hc : 0 < (box.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hbox
  have hcount' :
      (((box.product box).filter fun p => p.2 - p.1 ∈ F).card : ℝ) ≤
        (box.card : ℝ) * (F.card : ℝ) := by
    exact_mod_cast hcount
  push_cast
  refine le_trans ?_ (le_of_eq (mul_div_mul_left (F.card : ℝ) (box.card : ℝ) hc.ne'))
  apply div_le_div_of_nonneg_right _ (mul_nonneg hc.le hc.le)
  convert hcount' using 2
  congr 1
  ext p
  simp only [Finset.mem_filter]

private def diagonalEmbedding (d : ℕ) (hd : 0 < d) : ℕ ↪ (Fin d → ℤ) :=
  ⟨fun a _ => (a : ℤ), by
    intro a b h
    have hab : (a : ℤ) = (b : ℤ) := congrFun h ⟨0, hd⟩
    exact_mod_cast hab⟩

/-- The first \(n+1\) sites on the main diagonal of the lattice. -/
def latticeBox (d : ℕ) (hd : 0 < d) (n : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.range (n + 1)).map (diagonalEmbedding d hd)

@[simp]
theorem latticeBox_card (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (latticeBox d hd n).card = n + 1 := by
  simp [latticeBox]

theorem latticeBox_nonempty (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (latticeBox d hd n).Nonempty := by
  apply Finset.card_pos.mp
  simp

/-- The proportion of pairs with displacement in @F@ is at most
\( |F|/(n+1) \). -/
theorem latticeBox_nearFraction_le (d : ℕ) (hd : 0 < d) (n : ℕ)
    (F : Finset (Fin d → ℤ)) :
    nearFraction (latticeBox d hd n) (fun a b => b - a ∈ F) ≤
      (F.card : ℝ) / (n + 1 : ℝ) := by
  simpa only [latticeBox_card, Nat.cast_add, Nat.cast_one] using
    nearFraction_sub_le (latticeBox d hd n) (latticeBox_nonempty d hd n) F

theorem latticeBox_nearFraction_lt (d : ℕ) (hd : 0 < d)
    (F : Finset (Fin d → ℤ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, nearFraction (latticeBox d hd n) (fun a b => b - a ∈ F) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((F.card : ℝ) / ε)
  refine ⟨n, (latticeBox_nearFraction_le d hd n F).trans_lt ?_⟩
  have hden : (0 : ℝ) < n + 1 := by positivity
  have hcard : (F.card : ℝ) < ε * (n + 1) := by
    have hn' := (div_lt_iff₀ hε).mp hn
    nlinarith
  exact (div_lt_iff₀ hden).mpr hcard

end ArborealGas
