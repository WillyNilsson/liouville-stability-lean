# Submission metadata

**Title:** Stability of the Liouville property for nilpotent-by-abelian and linear groups

**Version:** 1.1, 13 December 2026

**Credit:** Willy Nilsson, project direction; ChatGPT/Codex, technical work and manuscript. Preserve the existing references and upstream statement attribution in `Proof/NOTICE`.

**Repository:** <https://github.com/WillyNilsson/liouville-stability-lean>

**Category:** math.PR; secondary math.GR.

**Keywords:** Poisson boundary; Liouville property; nilpotent-by-abelian groups; Laurent polynomials; Lean 4.

**Manuscript:** `Manuscript/source.pdf` (16 pages); LaTeX source in the same folder.

**Bibliography:** `references.bib`, with all 12 entries from the manuscript and their available identifiers.

**Citation review:** `Evidence/CITATION_REVIEW.md` records two rejected automatic DOI matches, the primary records used to retain the original citations, and the published version-two reference for the polynomial companion.

**Formal scope:** Written proof of the stability dichotomy and intrinsic prime criterion, supported by Lean formalizations of the finite orbit-entropy estimate and the Laurent spacing theorem. The full random-walk and group-classification statements are not formalized. Seven named expanded targets expose the formal quantifiers and hypotheses.

**Abstract:** Let G be a finitely generated group which is virtually nilpotent-by-abelian or linear over a field. We prove a dichotomy. Either every symmetric adapted measure of finite second moment is Liouville, or every adapted measure of finite entropy has nontrivial Poisson boundary. The alternatives are distinguished by a test on the prime quotients of cyclic modules. In characteristic zero the critical case requires two algebraically independent multipliers and a third multiplicatively independent one. The key step is an entropy inequality for random sums. A rank-three lattice of independent binary choices in an abelian normal subgroup suffices even when the projected walk spends a negligible proportion of its time on that lattice. Ordering a finite box and adding the future increments in reverse order gives the required bound. Lean verifies the finite orbit-entropy estimate and its Laurent polynomial input; the group dichotomy and prime criterion are written proofs.

The observed local verification status is recorded in `Evidence/STATUS.md`. No venue replay, independent human review, or exhaustive priority check is asserted by this metadata.
