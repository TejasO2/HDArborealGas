# HDArborealGas

A Lean 4 formalization of a high-dimensional arboreal gas argument. The main
theorem is [`highDimensionalArborealGas`](ArborealGas/Main.lean).

**Status.** The final conclusion is conditional on the remaining finite-volume
comparisons listed below. Lean checks the pressure comparison, the diffuse-field limit,
the two torus comparisons, the two lattice path expansions, and both edge-cut identities
from the stated literature inputs and the wired Gibbs rule. The repository
contains no `sorry` proofs or custom axioms.

## Main result

Fix a dimension `d ≥ 5` and a sufficiently large finite inverse temperature
β. The periodic estimates use a fixed sufficiently large scale base. Subject
to the hypotheses in the theorem, every translation-invariant wired Gibbs
law μ on the nearest-neighbour lattice ℤᵈ satisfies the following.

1. There are infinitely many infinite occupied trees almost surely.
2. The probability that the origin belongs to an infinite tree equals the
   positive periodic order parameter θ_d(β).
3. The probability that 0 and x belong to the same infinite tree is bounded
   by C(d, β)(1 + ‖x‖∞)^(4 − d), uniformly over these Gibbs laws.

An occupied tree is a connected component of the sampled forest.
[`GibbsSpecification.lean`](ArborealGas/GibbsSpecification.lean) defines the
wired exterior relation and the integrated Dobrushin–Lanford–Ruelle (DLR) rule.
[`Torus.lean`](ArborealGas/Torus.lean) defines the finite marked forest law
with bulk edge weight β and ghost-edge weight h.

## Literature inputs

| Lean input | Mathematical statement | Source |
| --- | --- | --- |
| One-site and two-point limits in `PeriodicData` | At sufficiently large β and sufficiently large scale base, take the volume to infinity at positive h and then let h decrease to zero. The limit of the origin-to-ghost probability is positive. The limiting bulk two-point probability in a tree disconnected from the ghost is bounded by C(1 + ‖x‖∞)^(2 − d). | Bauerschmidt, Crawford and Helmuth, [*Percolation transition for random forests in d ≥ 3*](https://arxiv.org/abs/2107.01878), Theorems 1.2–1.3, equations (1.3) and (1.7), and the proof of Theorem 1.5. |
| `WiredErgodicDecomposition` and `OneEndedInput` | Stationary Gibbs measures admit a wired representation at finite β and decompose into stationary ergodic wired Gibbs laws. Almost surely there is a unique infinite simple path from each vertex of an infinite tree. | Halberstam and Hutchcroft, [*Uniqueness of the infinite tree in low-dimensional random forests*](https://arxiv.org/abs/2302.12224), §2, Lemma 2.8, Corollaries 2.9 and 3.8–3.9, and Theorem 1.4. |
| `SpatialErgodicInput` | The fraction of sites belonging to infinite trees in a centered lattice cube converges almost surely to the stationary, ergodic origin-percolation probability. The centered cubes are a tempered Følner sequence. | Lindenstrauss, [*Pointwise theorems for amenable groups*](https://doi.org/10.1007/s002220100162), pointwise ergodic theorem for tempered Følner sequences. |
| `WeightedForestStarStability` | The incident-edge generating polynomial at the ghost vertex in a finite, positively weighted spanning forest is real stable. | Schubr, [*Stable star marginals and strict edge correlations for random forests*](https://research.luminaryoddities.org/degree-laws-and-edge-correlations-for-random-forests/v/3), preprint, edition 3, Theorem 1.1. |
| `StrongRayleighNegativeAssociation` | Increasing functions of disjoint sets of marks are negatively associated under a strongly Rayleigh law. | Borcea, Brändén and Liggett, [*Negative dependence and the geometry of polynomials*](https://arxiv.org/abs/0707.2340), Theorem 4.9. |
| `StrongRayleighStochasticCovering` | The mark laws conditioned on opposite values of one coordinate admit a coupling with at most one extra mark on the side conditioned to be absent. `StochasticCovering.lean` uses this input to construct a coupling when adding one boundary pin. | Pemantle and Peres, [*Concentration of Lipschitz functionals of determinantal and other strong Rayleigh measures*](https://arxiv.org/abs/1108.0687), Definition 2.1 and Proposition 2.2. |

## Reading the proof

- [`PressureComparison.lean`](ArborealGas/PressureComparison.lean) applies
  Jensen's inequality to the finite DLR expectation of the field weight.
  Deleting boundary edges leaves the same interior bulk weights in the box
  and torus, at a cost proportional to the boundary size. The torus
  log-partition increment is the integral of the singleton unmarked
  probability, which gives the lower bound on the density of infinite trees.
- [`DiffuseLimit.lean`](ArborealGas/DiffuseLimit.lean) applies the spatial
  ergodic theorem to the wired infinite class. At fixed total field mass, the
  contribution of that class has an explicit limit. It disappears as the
  total field mass increases once the pressure comparison supplies positive
  density.
- [`MarkedTorus.lean`](ArborealGas/MarkedTorus.lean) adds ghost marks at
  prescribed sites in distinct unmarked trees. This gives the exact
  weighted identity that transfers negative association of marks to the
  product bound for disjoint finite-tree patterns.
- [`TorusPathInsertion.lean`](ArborealGas/TorusPathInsertion.lean) inserts
  each prescribed path through distinct unmarked torus components, gaining
  one factor β per edge. The resulting path is unique, so deletion recovers
  the original forest and different prescribed paths contribute disjointly.
- [`PathInsertion.lean`](ArborealGas/PathInsertion.lean) uses the DLR odds
  to insert prescribed edges into distinct finite components. Uniqueness
  of the path inside a tree turns the insertion probabilities into the
  single-path and two-tree expansions.
- [`OneEnded.lean`](ArborealGas/OneEnded.lean) uses Kőnig's lemma to show
  that an occupied edge cannot have two infinite sides in a one-ended tree.
  [`CutProof.lean`](ArborealGas/CutProof.lean) then proves the two cut
  identities by one-edge resampling and counts the relevant paths.
- [`LatticeDecay.lean`](ArborealGas/LatticeDecay.lean) converts the
  two-connection bounds and cut identities into the convolution estimate.
  [`Counting.lean`](ArborealGas/Counting.lean) rules out any fixed positive
  finite number of infinite trees by comparing the lower bound on same-tree
  pairs with the decay estimate.

## Remaining manuscript hypotheses

The main theorem still takes an `ErgodicComparison` for each ergodic
component. The statements below are part of the manuscript proof.

| Remaining hypothesis | Checked supporting results |
| --- | --- |
| Comparison of the diffuse and uniform ghost fields in the random wired quotient | [`DiffuseWindow.lean`](ArborealGas/DiffuseWindow.lean) writes the actual diffuse probability as a common-window average of DLR expectations. [`WiredQuotient.lean`](ArborealGas/WiredQuotient.lean) identifies augmented connectivity after resampling with connectivity in the finite wired quotient. [`BoundaryProof.lean`](ArborealGas/BoundaryProof.lean) passes the pointwise comparison through weighted averaging. [`JointMarkSqueeze.lean`](ArborealGas/JointMarkSqueeze.lean) derives the pointwise squeeze from negative association for a joint law of test marks and added-field marks. Construction of that law in the actual wired quotient remains open in Lean. |
| Vanishing weighted boundary error between the quotient and torus | [`BoundaryPinContraction.lean`](ArborealGas/BoundaryPinContraction.lean) identifies the labelled forest laws after all boundary pins with a common normalized core law. [`BoundaryCoupling.lean`](ArborealGas/BoundaryCoupling.lean) bounds the spatial error from pinning couplings with a common pinned law, and [`BoundaryProof.lean`](ArborealGas/BoundaryProof.lean) carries that error through the weighted integral. The remaining step is to relate the concrete mark marginals to the labelled model and construct the coupling chain using stochastic covering for those marginals. |

## Build and audit

With [Elan](https://github.com/leanprover/elan) installed, run the commands
below from the repository root. The manifest pins Lean and Mathlib to
version 4.19.0.

    lake exe cache get
    lake build
    lake env lean Audit.lean

[`Audit.lean`](Audit.lean) prints the axiom dependencies of the main theorem
and supporting results. Lean reports only the usual foundational axioms
`propext`, `Classical.choice`, and `Quot.sound`. The theorem signatures
record the explicit mathematical hypotheses.
