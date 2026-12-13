# Submission metadata

**Title:** Stability of the Liouville property for nilpotent-by-abelian and linear groups

**Manuscript version:** 1.2, 13 December 2026; proposed certXiv v2, revising v1.

**Credit:** Willy Nilsson, project direction; ChatGPT/Codex, technical work and manuscript. Other contributors and the original polynomial-statement attribution remain credited in the manuscript and unchanged `Proof/NOTICE`.

**Repository:** <https://github.com/WillyNilsson/liouville-stability-lean>

**Public base:** `abcc64c4dd85fe3981962fb54f39e80a3387527e`. The revision source commit must be supplied after publication; it is not guessed here.

**Category:** math.PR; secondary math.GR.

**Keywords:** Poisson boundary; Liouville property; nilpotent-by-abelian groups; Laurent polynomials; Lean 4.

**Manuscript:** `Manuscript/source.pdf` (16 pages); LaTeX source in the same folder.

**Bibliography:** `references.bib`, matching all 12 manuscript entries. `Evidence/PRIMARY_SOURCE_CHECK.md` supplies exact versioned PDF hashes and printed-page locators for the comparisons checked in this revision. Earlier rejected DOI matches remain rejected.

**Formal scope:** Written proof of the stability dichotomy and intrinsic prime criterion, supported by Lean formalizations of the finite orbit-entropy estimate and the Laurent spacing theorem. The full random-walk and group-classification statements are not formalized. Seven named expanded targets expose the actual finite quantifiers and hypotheses.

**Verification:** All formal inputs are unchanged. The v1 venue Lean job verified the base source at TCB-0. Historical local source elaboration, forty axiom reports and the 467.312-second whole-import fresh replay remain separate evidence. The new source-to-object linkage identifies the exact earlier polynomial elaboration and matching reused object; no new Lean run is claimed for manuscript 1.2. A v2 venue result is pending its own submission and execution.

**Revision:** Correct adaptedness in the ambient-group extension comparison and first-return lemma; explicitly separate nonamenability from the prime test; retain Theorem 1's measure classes; qualify historical audit language and external-proof attribution. See `REVIEW_RESPONSE.md`.

**Abstract:** Let $G$ be a finitely generated group which is virtually nilpotent-by-abelian or linear over a field. We prove a dichotomy. Either every symmetric adapted measure of finite second moment is Liouville, or every adapted measure of finite entropy has nontrivial Poisson boundary. Nonamenable linear groups lie in the second alternative. For the remaining groups, a test on the prime quotients of cyclic modules after passage to a finite-index nilpotent-by-abelian subgroup distinguishes the alternatives. In characteristic zero the critical case requires two algebraically independent multipliers and a third multiplicatively independent one. The key step is an entropy inequality for random sums. A rank-three lattice of independent binary choices in an abelian normal subgroup suffices even when the projected walk spends a negligible proportion of its time on that lattice. Ordering a finite box and adding the future increments in reverse order gives the required bound. Lean verifies the finite orbit-entropy estimate and its Laurent polynomial input; the group dichotomy and prime criterion are written proofs.
