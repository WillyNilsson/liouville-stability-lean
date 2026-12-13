# Liouville stability: manuscript and finite formal components

Public preparation version 1.1, 13 December 2026. Project direction: Willy Nilsson. Mathematical, formal and manuscript work: ChatGPT/Codex. Other contributors and the origin of the incorporated polynomial statement remain credited in the manuscript and `Proof/NOTICE`.

This repository accompanies **Stability of the Liouville property for nilpotent-by-abelian and linear groups**. It contains the written proof, the finite orbit-entropy development, and its Laurent polynomial input. It does **not** formalize the full group dichotomy, the prime criterion, or the Poisson-boundary applications.

- [Manuscript](Manuscript/source.pdf) and [LaTeX source](Manuscript/source.tex).
- [Exact claim map](CLAIM_MAP.md), including the hypotheses of each expanded target.
- [Replay instructions](REPLAY.md) and [revision notes](REVISION_NOTES.md).
- [Bounded hypothesis review](BOUNDED_REVIEW.md), retained as a historical source review.
- [Formal project](Proof), pinned to Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The seven named statements in `Proof/StabilityTarget.lean` expose results already proved by the two underlying modules. Naming them adds no new mathematical conclusion. The ordinary-polynomial question, its upstream formal statement and a separate public proof submission are credited in the manuscript and notice. No independent human verification or exhaustive priority review is claimed.

## Scope of verification

The main finite theorem gives a lower bound for expected entropy of subset sums at every positive integer horizon. Its hypotheses include an injected rank-three lattice, positive mixture weights with `48 * eps ≤ eta`, the probability constraint `eps + eta ≤ 1`, a dissociated finite box, and an orbit whose translates are additive automorphisms. A second theorem constructs a single Laurent dilation that works uniformly in the horizon and extra directions. A closed quotient model gives the explicit bound `n * log 2 / 192`.

The formal `Law` is a positive unital linear expectation on all real functions. It includes finite laws. A general countably supported distribution cannot be inserted into that structure without an additional argument. The manuscript passes to a countable residual law by finite approximation at each fixed horizon; that passage, the group-endpoint entropy identification, the entropy-rate limit, and the module and group reductions remain written proofs.

The local source checks, all forty requested axiom reports, and the complete imported graph's fresh kernel replay have passed. `Evidence/STATUS.md` records their exact scope, measurements and source identities. A local successful build or replay is not a certXiv receipt. The repository URL is <https://github.com/WillyNilsson/liouville-stability-lean>.
