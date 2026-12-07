# HDArborealGas

A Lean 4 formalization of a conditional proof that the high-dimensional arboreal
gas has infinitely many infinite trees. Start with
[`highDimensionalArborealGas`](ArborealGas/Main.lean#L589).

**Status.** Lean checks the proof from the explicit theorem hypotheses through
the final probability bounds. The current hypotheses include both results from
the literature and intermediate statements from the manuscript. The remaining
Lean work is to derive those intermediate statements for the concrete model
from the literature inputs. There are no `sorry` proofs or custom axioms.

## Main result

Fix `d ≥ 5` and a sufficiently large finite inverse temperature β, in the range
of the assumed periodic estimates. Under the hypotheses below, every
translation-invariant wired Gibbs law μ on the nearest-neighbour lattice
ℤᵈ satisfies three conclusions.

1. There are infinitely many infinite occupied trees almost surely.
2. The probability that the origin lies in an infinite tree equals the
   positive periodic order parameter θ_d(β).
3. The probability that 0 and x lie in the same infinite occupied tree
   is at most C(d, β)(1 + ‖x‖∞)^(4 − d). The constant is uniform over the
   eligible Gibbs laws.

An occupied tree is a connected component of the sampled forest.
The wired equivalence relation belongs to the Gibbs specification.
[`GibbsSpecification.lean`](ArborealGas/GibbsSpecification.lean)
defines the finite-volume wiring and derives local resampling odds.
[`Torus.lean`](ArborealGas/Torus.lean) defines the marked torus forest law,
with bulk edge weight β and ghost edge weight h.

## Results from the literature

| Source | Result used and where it enters |
| --- | --- |
| Roland Bauerschmidt, Nicholas Crawford and Tyler Helmuth, [*Percolation transition for random forests in d ≥ 3*](https://arxiv.org/abs/2107.01878), Theorems 1.2–1.3, equations (1.3) and (1.7), and the proof of Theorem 1.5 | At sufficiently large β, take the torus-volume limit at fixed h > 0 and then send h down to zero. The resulting order parameter is positive, and the two-point probability of a bulk connection in an unmarked tree is bounded by C(1 + ‖x‖∞)^(2 − d). `PeriodicData` records these estimates for the concrete observables. |
| Noah Halberstam and Tom Hutchcroft, [*Uniqueness of the infinite tree in low-dimensional random forests*](https://arxiv.org/abs/2302.12224), §2, Lemma 2.5, Corollaries 2.9 and 3.8–3.9, and Theorem 1.4 | At finite β the stationary Gibbs specification uses wired augmentation. The stationary ergodic decomposition supplies `WiredErgodicDecomposition`. Almost-sure one-endedness is the geometric input for the first cut. The code starts from the wired formulation, and the use of one-endedness to establish the cut identity remains in the manuscript bridge. |
| Robin Pemantle and Yuval Peres, [*Concentration of Lipschitz functionals of determinantal and other strong Rayleigh measures*](https://arxiv.org/abs/1108.0687), Definition 2.1 and Proposition 2.2 | Strongly Rayleigh laws have stochastic covering. Conditioning a further coordinate gives a coupling on the remaining coordinates whose discrepancy consists of at most one mark. `Marks.lean` and `FiniteCoupling.lean` check consequences of the finite couplings. Their construction for the concrete marked forest laws remains an input. |

Real stability of the optional-mark polynomial is the input that puts the marked
forest laws in the scope of stochastic covering. The manuscript gives a
direct argument and cites Schubr's *Stable star marginals and strict edge
correlations for random forests*, Theorem 2.1, for the same stability input.
The application to the torus mark inequalities and wired quotient couplings
remains outside the checked proof.

## Remaining Lean obligations

The `bridge` argument in the main theorem supplies the following
manuscript-specific estimates and identities in each ergodic component.

| Obligation | What Lean already checks |
| --- | --- |
| Finite-volume pressure comparison, including Jensen's inequality and the vanishing surface error | The two limit passages from the pressure inequality to the probability that the origin tree is finite. |
| Weighted comparison with the wired boundary, using one translation window for the full pattern and each singleton | The finite mark comparison conditional on a coupling, finite coupling gluing, and the limit transfer from weighted estimates in a common window. |
| The radius limit at each fixed diffuse-field mass | The normalized tilt on the actual wired classes and the passage from the fixed-mass limit formula to the finite-tree pattern probabilities. |
| The single-path, double-path and two edge-cut identities | Local Gibbs resampling odds, the measurable finite path and boundary counts, and the probability and convolution bounds deduced from the identities. |

Two finite-torus inputs also remain explicit in `PeriodicData`. They are the
product inequality for disjoint test sets and the comparison of a finite list of
prescribed lattice paths with a torus connection event.

## Reading the proof

- [`Pressure`](ArborealGas/Pressure.lean) and [`Density`](ArborealGas/Density.lean) identify the finite-tree
  pattern probabilities with periodic limits. The smaller-to-larger field
  comparison bounds a discrepancy for a finite set by its singleton
  discrepancies.
- [`Paths`](ArborealGas/Paths.lean) turns finite-pattern bounds into bounds on
  one and two finite connections. The two-connection product estimate and
  equation (7) extend to stationary mixtures in
  [`connectionBounds_of_stationaryMixture`](ArborealGas/Main.lean#L485).
- [`EventLemmas`](ArborealGas/EventLemmas.lean) and
  [`LatticeDecay`](ArborealGas/LatticeDecay.lean) connect the cut identities
  to the lattice convolution and prove the exponent 4 − d.
- [`Counting`](ArborealGas/Counting.lean) rules out any fixed positive finite
  number of infinite trees. The squared component masses give a positive
  lower bound on the same-tree pair average, while the connection bound
  makes that average tend to zero.

## Build and audit

With [Elan](https://github.com/leanprover/elan) installed, run these commands
from the repository root. The toolchain and manifest pin Lean and Mathlib to
version 4.19.0.

    lake exe cache get
    lake build
    lake env lean Audit.lean

[`Audit.lean`](Audit.lean) prints axiom dependencies for the main theorem and
key supporting results. The only axiom dependencies are among `propext`,
`Classical.choice`, and `Quot.sound`. The explicit mathematical hypotheses
are visible in the types of the declarations.
