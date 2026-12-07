import ArborealGas.MarkedForest

/-! # Exact finite-law statements used from the literature

The definitions use the same finite probability spaces as the marked
arboreal gas. Schubr's star theorem and Borcea–Brändén–Liggett's
negative association theorem are stated as parameters.
-/

namespace ArborealGas

open scoped BigOperators

/-- The generating polynomial of a finite mark law, evaluated at complex arguments. -/
noncomputable def markGeneratingPolynomial {V : Type*} [Fintype V] [DecidableEq V] (m : Finset V → ℝ)
    (z : V → ℂ) : ℂ := ∑ A, (m A : ℂ) * ∏ a ∈ A, z a

/-- In the hypotheses below the mass is nonnegative, so its coefficients
are real. Real stability means nonvanishing in the open upper half-plane. -/
def StronglyRayleigh {V : Type*} [Fintype V] [DecidableEq V] (m : Finset V → ℝ) : Prop :=
  ∀ z : V → ℂ, (∀ a, 0 < (z a).im) → markGeneratingPolynomial m z ≠ 0

/-- Average of an observable under a finite mark law. -/
noncomputable def markExpectation {V : Type*} [Fintype V] [DecidableEq V] (m : Finset V → ℝ)
    (f : Finset V → ℝ) : ℝ := ∑ A, m A * f A

/-- The negative association consequence of Theorem 4.9 of
Borcea–Brändén–Liggett (arXiv:0707.2340). -/
def StrongRayleighNegativeAssociation : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : Finset V → ℝ),
    (∀ A, 0 ≤ m A) → (∑ A, m A) = 1 → StronglyRayleigh m →
    ∀ U W : Finset V, Disjoint U W →
      ∀ f g : Finset V → ℝ, Monotone f → Monotone g →
      (∀ A B, A ∩ U = B ∩ U → f A = f B) →
      (∀ A B, A ∩ W = B ∩ W → g A = g B) →
      markExpectation m (fun A => f A * g A) ≤ markExpectation m f * markExpectation m g

/-- The product-weighted spanning forest measure with bulk host graph H,
bulk edge weights w, and ghost-edge weights t. -/
noncomputable def ghostForestWeight {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (w : Sym2 V → ℝ) (t : V → ℝ)
    (G : SimpleGraph (Option V)) : ℝ := by
  classical
  exact if torusBulk G ≤ H ∧ G.IsAcyclic then
    (∏ e ∈ (torusBulk G).edgeFinset, w e) * (∏ a ∈ ghostMarks G, t a)
    else 0

/-- The ghost-edge marginal of the weighted spanning forest law. -/
noncomputable def ghostMarkMass {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (w : Sym2 V → ℝ) (t : V → ℝ)
    (A : Finset V) : ℝ := by
  classical
  exact (∑ G ∈ Finset.univ.filter (fun G => ghostMarks G = A), ghostForestWeight H w t G) /
    (∑ G, ghostForestWeight H w t G)

/-- Schubr's weighted star-marginal theorem, with the star centered at
the ghost vertex. The edges of the host can have arbitrary positive weights. -/
def WeightedForestStarStability : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (t : V → ℝ),
    (∀ e ∈ H.edgeSet, 0 < w e) → (∀ a, 0 < t a) →
    StronglyRayleigh (ghostMarkMass H w t)

end ArborealGas
