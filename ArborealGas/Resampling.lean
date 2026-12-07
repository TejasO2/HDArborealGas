import Mathlib

/-!
# Odds in the local Gibbs specification

The admissible sets encode acyclicity in the boundary quotient. For any
fixed exterior, replacing one admissible interior state by another with
k additional edges multiplies its conditional mass by β^k. The same
identity holds after integrating over an exterior event on which both
states are admissible.
-/

open MeasureTheory
open scoped BigOperators

namespace ArborealGas

variable {Edge : Type*} [DecidableEq Edge]

noncomputable def localNormalizer (β : ℝ) (inside : Finset Edge)
    (admissible : Finset Edge → Prop) : ℝ := by
  classical
  exact ∑ A ∈ inside.powerset, if admissible A then β ^ A.card else 0

noncomputable def localMass (β : ℝ) (inside : Finset Edge)
    (admissible : Finset Edge → Prop) (A : Finset Edge) : ℝ := by
  classical
  exact if A ⊆ inside ∧ admissible A then β ^ A.card / localNormalizer β inside admissible else 0

omit [DecidableEq Edge] in
theorem localNormalizer_pos {β : ℝ} (hβ : 0 ≤ β) (inside : Finset Edge)
    (admissible : Finset Edge → Prop) (hEmpty : admissible ∅) :
    0 < localNormalizer β inside admissible := by
  classical
  unfold localNormalizer
  refine lt_of_lt_of_le zero_lt_one ?_
  have hmem : (∅ : Finset Edge) ∈ inside.powerset := by simp
  have h := Finset.single_le_sum
    (f := fun A : Finset Edge => if admissible A then β ^ A.card else 0)
    (fun A _ => by
      change 0 ≤ if admissible A then β ^ A.card else 0
      split <;> positivity) hmem
  simpa [hEmpty] using h

theorem localMass_eq_pow_mul (β : ℝ) (inside : Finset Edge)
    (admissible : Finset Edge → Prop) {A B : Finset Edge} {k : ℕ}
    (hA : A ⊆ inside) (hB : B ⊆ inside)
    (hAllowedA : admissible A) (hAllowedB : admissible B)
    (hCount : B.card = A.card + k) :
    localMass β inside admissible B = β ^ k * localMass β inside admissible A := by
  simp only [localMass, hA, hB, hAllowedA, hAllowedB, and_self, if_true, hCount, pow_add]
  rw [mul_comm (β ^ A.card), mul_div_assoc]

theorem localMass_edge_odds (β : ℝ) (e : Edge) (admissible : Finset Edge → Prop)
    (hClosed : admissible ∅) (hOpen : admissible {e}) :
    localMass β {e} admissible {e} = β * localMass β {e} admissible ∅ := by
  simpa using localMass_eq_pow_mul β {e} admissible (A := ∅) (B := {e}) (k := 1)
    (Finset.empty_subset _) (fun _ h => h) hClosed hOpen (by simp)

theorem integrated_localMass_eq_pow_mul {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {E : Set Ω} (hE : MeasurableSet E) (β : ℝ) (inside : Finset Edge)
    (admissible : Ω → Finset Edge → Prop) {A B : Finset Edge} {k : ℕ}
    (hA : A ⊆ inside) (hB : B ⊆ inside)
    (hAllowedA : ∀ ω ∈ E, admissible ω A) (hAllowedB : ∀ ω ∈ E, admissible ω B)
    (hCount : B.card = A.card + k) :
    (∫ ω in E, localMass β inside (admissible ω) B ∂ν) =
      β ^ k * ∫ ω in E, localMass β inside (admissible ω) A ∂ν := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun hE fun ω hω =>
    localMass_eq_pow_mul β inside (admissible ω) hA hB
      (hAllowedA ω hω) (hAllowedB ω hω) hCount

end ArborealGas
