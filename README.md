# HDArborealGas

A Lean 4 formalization of a high-dimensional arboreal gas argument. The main
theorem is [`highDimensionalArborealGas`](ArborealGas/Main.lean).

**Status.** Lean checks the main theorem and the uniqueness corollary from
the literature inputs below. The comparisons, limit arguments, identities
and finite-forest reconstruction are proved in the repository. The
formalization contains no `sorry` proofs or custom axioms.

## Main result

Fix a dimension `d ≥ 5` and a sufficiently large finite inverse temperature
β in the range of the periodic estimates, with a fixed sufficiently large
scale base. Every translation-invariant wired Gibbs law μ on the
nearest-neighbour lattice ℤᵈ then satisfies the following.

1. There are infinitely many infinite occupied trees almost surely.
2. The probability that the origin belongs to an infinite tree equals the
   positive periodic order parameter θ_d(β).
3. The probability that 0 and x belong to the same infinite tree is bounded
   by C(d, β)(1 + ‖x‖∞)^(4 − d), uniformly over these Gibbs laws.

**Uniqueness corollary.** For each such d and β, there is at most one
translation-invariant wired Gibbs law on the occupied edges. A sample
from any such law has infinitely many infinite trees almost surely, by
the main theorem. [`highDimensionalArborealGas_atMostOneGibbsLaw`](ArborealGas/Uniqueness.lean)

An occupied tree is a connected component of the sampled forest.
[`GibbsSpecification.lean`](ArborealGas/GibbsSpecification.lean) defines the
wired exterior relation and the integrated Dobrushin–Lanford–Ruelle (DLR) rule.
At finite β, Halberstam and Hutchcroft's wired augmentation identifies
the usual stationary arboreal-gas Gibbs laws with this formulation.
[`Torus.lean`](ArborealGas/Torus.lean) defines the finite marked forest law
with bulk edge weight β and ghost-edge weight h.

## Literature inputs

| Lean input | Mathematical statement | Source |
| --- | --- | --- |
| One-site and two-point limits in `PeriodicData` | At sufficiently large β and sufficiently large scale base, take the volume to infinity at positive h and then let h decrease to zero. The limit of the origin-to-ghost probability is positive. The limiting bulk two-point probability in a tree disconnected from the ghost is bounded by C(1 + ‖x‖∞)^(2 − d). | Bauerschmidt, Crawford and Helmuth, [*Percolation transition for random forests in d ≥ 3*](https://arxiv.org/abs/2107.01878), Theorems 1.2–1.3, equations (1.3) and (1.7), and the proof of Theorem 1.5. |
| `WiredErgodicDecomposition` and `OneEndedInput` | Stationary Gibbs measures admit a wired representation at finite β and decompose into stationary ergodic wired Gibbs laws. Almost surely there is a unique infinite simple path from each vertex of an infinite tree. | Halberstam and Hutchcroft, [*Uniqueness of the infinite tree in low-dimensional random forests*](https://arxiv.org/abs/2302.12224), §2, Lemma 2.8, Corollaries 2.9 and 3.8–3.9, and Theorem 1.4. |
| `WiredUSFResampling` (uniqueness corollary) | Given the infinite-site set and the finite forest, the infinite edges have the wired uniform spanning forest law on the nearest-neighbour graph induced by the infinite sites. The Lean input states the equivalent resampling identity using this common kernel. | Halberstam and Hutchcroft, [*Uniqueness of the infinite tree in low-dimensional random forests*](https://arxiv.org/abs/2302.12224), Theorem 1.3(2). |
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

## The finite-volume comparisons

The pressure comparison gives the lower density bound. To identify the
entire finite-tree pattern law, the proof averages over shifts of a compact
field with fixed total mass. Inside each box, the Gibbs rule conditions on
the exterior configuration and produces a finite wired quotient.

- [`CompactFieldResampling.lean`](ArborealGas/CompactFieldResampling.lean)
  identifies the compact field in that quotient with the diffuse tilt of
  the original Gibbs law.
- [`BoundaryComparison.lean`](ArborealGas/BoundaryComparison.lean) compares
  the uniform-field quotient and torus laws after pinning their boundary
  marks. They give the same normalized law after contraction. Stochastic
  covering bounds the number of interior discrepancies by the number of
  pins, and their contribution vanishes after averaging over shifts.
- [`WiredFieldSqueeze.lean`](ArborealGas/WiredFieldSqueeze.lean) combines
  parallel edge weights in the finite wired quotient and applies negative
  association to a joint law of test marks and added-field marks.
  [`WeightedCompactComparison.lean`](ArborealGas/WeightedCompactComparison.lean)
  averages the comparison using the same shifts and weights for the full
  pattern and each singleton.

The spatial ergodic theorem controls the diffuse radius limit at fixed
mass. The later mass limit removes the contribution of the infinite wired
class. Together with the boundary estimates, this identifies finite-tree
patterns in each ergodic component with their common torus limits.

## Recovering the Gibbs law

Let δ(S) be the probability that the sites of S lie in distinct finite
trees. `finitePatterns_of_stationaryMixture` identifies δ for every
translation-invariant Gibbs law. The uniqueness proof proceeds as follows.

1. Deleting an occupied edge from a tested site detaches a finite tree
   containing the other endpoint. If both endpoints were already tested,
   occupancy is impossible. Otherwise the new endpoint joins the separation
   test and the wired local odds give one factor of β. Iteration determines
   every all-open test on incident edges under the separation event, hence
   the probability that S is isolated. Exact finite-volume odds then give
   the probability of any prescribed forest on S with every other incident
   edge closed. [`FiniteEdgeLaw.lean`](ArborealGas/FiniteEdgeLaw.lean)
2. Compatible exact patterns combine by taking unions, so their probabilities
   determine their joint indicator law. Every finite component is detected
   by one of these patterns, including singleton components. A measurable
   decoder recovers both the finite occupied edges and the infinite-site
   mask. [`FiniteForestLaw.lean`](ArborealGas/FiniteForestLaw.lean)
3. Resampling the infinite edges with the kernel in Theorem 1.3(2) recovers
   the entire edge law from that joint law.
   [`Uniqueness.lean`](ArborealGas/Uniqueness.lean)

## Build and audit

With [Elan](https://github.com/leanprover/elan) installed, run the commands
below from the repository root. The manifest pins Lean and Mathlib to
version 4.19.0.

    lake exe cache get
    lake build
    lake env lean Audit.lean

[`Audit.lean`](Audit.lean) prints the axiom dependencies of the main theorem,
the uniqueness corollary and supporting results. Lean reports only the
usual foundational axioms `propext`, `Classical.choice`, and `Quot.sound`.
The theorem signatures record the literature hypotheses explicitly as
parameters.
