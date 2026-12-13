# Claim and formal scope map

Public preparation version 1.1, 13 December 2026. This map identifies mathematical statements, not merely files that happen to compile. All seven targets below are in the namespace `StabilityTarget` and are proved from the original modules without changing their statements.

| Written or supporting claim | Formal source declaration | Named expanded target | Essential scope and hypotheses |
|---|---|---|---|
| Ordinary irreducible spaced-polynomial statement | `OMA.S_mo_466903.main` | `StabilityTarget.ordinary_spacing_expanded` | Nonzero irreducible integer multivariate polynomial, excluding generalized cyclotomic divisors; one positive dilation excludes divisibility of every nonzero polynomial with coefficients in `{-1,0,1}`. |
| Ordinary uniform exponential coefficient growth | `Spacing.exponential` | `StabilityTarget.ordinary_height_expanded` | Irreducible, not generalized cyclotomic, and not constant; the target gives `0 < r < 1` and a threshold, then a coefficient with `1 < norm(coeff) * r^N` for each dilated multiple. |
| Laurent irreducible spacing equivalence | `Spacing.laurent_iff` | `StabilityTarget.laurent_spacing_iff_expanded` | Irreducible in the integer group algebra on `Fin k → ℤ`; spacing is equivalent to exclusion of a divisor of a difference of two distinct monomials. Both sides are expanded in the target. |
| One Laurent flat witness for all positive dilations | `Spacing.simultaneous_witness` | `StabilityTarget.simultaneous_flat_witness_expanded` | Nonzero divisor and failure of Laurent spacing; one nonzero flat Laurent polynomial works for **every** positive dilation. |
| Laurent uniform exponential coefficient growth | `Spacing.laurent_growth` | `StabilityTarget.laurent_height_expanded` | Irreducible, binomial exclusion, and not a divisor of any nonzero integer constant; one `c > 1` and one threshold work for all nonzero dilated multiples. |
| Closed rank-three quotient model | `OrbitEntropy.witness` | `StabilityTarget.concrete_entropy_expanded` | Irreducible Laurent polynomial in three variables with binomial exclusion. There exists one positive dilation, chosen before the horizon, such that every positive horizon has expected subset-sum entropy at least `n * log 2 / 192`. |
| Conditional finite orbit-entropy bound | `OrbitEntropy.Model.orbit_entropy` | `StabilityTarget.finite_entropy_expanded` | A `Model`, an orbit map with translations by additive automorphisms, a positive horizon, and nodup subset sums on the finite lattice box; expected entropy is at least `n * eps * (log 2 / 2)`. |

## Definitions carrying substantive hypotheses

The `Model` structure in `Proof/OrbitEntropy.lean` supplies an injective additive lattice map, switch and cube displacements, a residual `Law`, `eps > 0`, `48 * eps ≤ eta`, and `eps + eta ≤ 1`. These are mathematical hypotheses of the final entropy target, even where they are bundled as a structure. The supplied linear order is an auxiliary ordering of the additive group; it is not assumed to be translation invariant. The entropy conclusion concerns the multiset of all subset sums, with multiplicity, at a finite horizon.

The joint declaration `OrbitEntropy.laurent_process` is stronger than the closed example in one direction: its dilation is independent of the horizon and all extra model directions. It assumes an additive map out of the Laurent ring whose kernel is contained in the ideal of multiples of the irreducible, an agreement between the lattice orbit and the dilated monomial images, and translation by additive automorphisms. The theorem supplies the dissociation hypothesis used by `Model.orbit_entropy`; it does not construct an arbitrary group random walk or prove a boundary statement.

`Law` is a positive, unital linear expectation defined on **all** real-valued functions. The finite-law constructor is included. This interface is not a formalization of arbitrary countably supported probability laws with possibly unbounded integrands.

## Claims proved in writing

| Manuscript claim or passage | Status in this package |
|---|---|
| Theorem 1: the Liouville stability dichotomy for the stated virtually nilpotent-by-abelian and linear groups | Written proof; no corresponding Lean statement. |
| Theorem 2: intrinsic prime-quotient criterion and its independence of the chosen abelian normal series | Written proof; no corresponding Lean statement. |
| Construction of switch/cube words from an arbitrary adapted finite-entropy walk | Written proof. Group generation and semigroup generation are distinguished in the manuscript. |
| Identification of switch-sum entropy with conditional group-endpoint entropy | Written proof. |
| Finite-to-countable residual-law approximation and passage to the entropy rate | Written proof. The approximation is made at each fixed horizon using the bound between zero and `n * log 2`. |
| Negative direction, split-extension comparison, finite-index passage, prime filtrations and linear-group reductions | Written proofs using the cited external results. |
| Drift example explaining why symmetry/centering cannot simply be dropped | Written example. It is not replaced by the finite entropy targets. |

The focused review in `BOUNDED_REVIEW.md` found no concrete hypothesis defect in the portions examined. It was not an end-to-end referee report, independent human review, novelty certification, or proof of the unformalized chain. The main theorem retains its original measure classes: symmetric adapted laws of finite second moment in the Liouville alternative, and adapted laws of finite entropy in the positive-entropy alternative. The conclusion in the latter is absolute entropy, not the stronger relative-entropy statement studied in the separate Rates manuscript.

## Evidence interpretation

The exact observed results and source hashes are in `Evidence`. All forty axiom reports passed: seven named expanded targets and 33 underlying declarations, each using only `propext`, `Classical.choice` and `Quot.sound`. The complete `LiouvilleStability` import graph subsequently passed `leanchecker --fresh -v LiouvilleStability` with all formal inputs unchanged. `Evidence/kernel-results.json` records the actual command, runtime, memory and input hashes. `Evidence/dependency-results.json` records the pinned dependency source checks.

These results cover the finite mathematical statements above and their Lean dependencies. They do not prove the unformalized group-level chain or assert a venue decision. The initial reused object for the unchanged polynomial source is documented separately from the fresh kernel replay.
