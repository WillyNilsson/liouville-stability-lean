# Preparation changes in version 1.1

13 December 2026. Willy Nilsson directed the work; ChatGPT/Codex prepared these changes.

The mathematical manuscript was based on the private `paper-review` revision `aec8694f601890141c55b430f49daa37ede489eb`. The original manuscript, proof-source hashes and bounded review are recorded in `BASE_PROVENANCE.json` and `BOUNDED_REVIEW.md`. Those files describe the earlier source review; their “no new execution” statements do not describe later checks recorded separately in `Evidence`.

Version 1.1 makes the following preparation changes:

1. The standalone Lake project declares the two mathematical modules, their statement target, and a small `LiouvilleStability` root importing that target. The root is the default build target and matches the package name for reliable default replay. The inherited shared-project configuration referred to 18 unrelated libraries that are not part of this package.
2. The seven anonymous expanded target checks receive permanent names in the `StabilityTarget` namespace. Their statements and proofs are unchanged. Seven axiom-report commands are added for the new names.
3. `OrbitEntropy.lean` and `SpacedPolynomials.lean` remain byte-identical to the reviewed source. The upstream notice and license are preserved.
4. The manuscript is labeled public version 1.1, links the public replay repository and the polynomial companion, and states the boundary of formal coverage in both its abstract and verification section. No theorem hypothesis or mathematical proof is changed by this preparation revision.
5. The claim map, reproduction instructions, integrity checker and observed evidence accompany the package.
6. A BibTeX bibliography matches all 12 manuscript entries. The Mal'cev source receives its primary MathNet link, and the polynomial companion is cited as certXiv:2612.00064 version 2. Two incorrect inferred DOI matches were rejected and documented in `Evidence/CITATION_REVIEW.md`; the original Choquet–Deny reference is retained without an invented DOI.

The changes do not formalize the full Liouville dichotomy or the prime criterion. They do not assert independent human verification, exhaustive novelty, or a certXiv replay. A venue record, if subsequently created, must be tied to the exact published source revision and its own observed result.
