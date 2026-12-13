# Response to the public certXiv v1 review

Manuscript 1.2; proposed certXiv v2. This response addresses public review `rev-2a51953c3371` of [certXiv:2612.00072 v1](https://certxiv.org/abs/certxiv:2612.00072/stability-of-the-liouville-property-for-nilpotent-by-abelian-and-linear-groups). The base source is `abcc64c4dd85fe3981962fb54f39e80a3387527e`. Willy Nilsson directed the project; ChatGPT/Codex made the revisions and the bounded checks described here.

## 1. Ambient-group Liouville in the extension comparison

The objection is correct for the previous manuscript's convention. Its comparison paragraph omitted adaptedness of the first law. On the ambient group of integers, the symmetric law supported on `{-2,2}` has the nonconstant bounded harmonic function `m ↦ (-1)^m`; the law on `{-1,1}` is Liouville, and both project to the same law on the trivial quotient.

The revised paragraph assumes that the first law generates its ambient group as a group and retains semigroup generation for the second law. It explains the generated-subgroup convention in the cited EF definition and includes the counterexample. The actual layer proof already assumes a nondegenerate first law and constructs a nondegenerate split law. The cyclic case, prime-filtration quotients, truncated split laws and full split law now state why the required generation properties hold. The main dichotomy's original measure classes are unchanged.

## 2. Scope of the prime test and the return lemma

The abstract now handles nonamenable linear groups separately in the positive-entropy alternative. The prime test is applied after passage to the finite-index nilpotent-by-abelian setting, which covers the remaining amenable linear case. Theorem 2's introduction explicitly names that setting. Theorem 1 still includes nonamenable linear groups: its written entropy criterion gives approximate invariance from zero entropy for adapted laws, and hence amenability.

The first-return lemma now starts with an adapted law. The proof explains that the support-generated group acts transitively on the finite coset space and that inverse permutations are positive powers. Thus the coset chain is irreducible even when the law does not generate the whole group as a semigroup. The existing loop and Schreier-generator argument gives adaptedness of the return law. Entropy, symmetry and moment claims retain their original scope, with finite generation made explicit for word moments.

## 3. Primary-source traceability and attribution

`Evidence/PRIMARY_SOURCE_CHECK.md` identifies the exact retrieved PDFs, hashes, printed pages and theorem numbers. The EF convention check is separated from the interval-order observation. EFR and Forghani–Frisch are pinned to their first versions; the latter comparison now says precisely that the cited statements do not impose finite second word moment. The separate public polynomial submission remains credited without presenting that citation as an independent proof audit. No priority claim or exhaustive novelty review is added.

## 4. Finite formal coverage and source-to-object evidence

The seven named expanded targets in `CLAIM_MAP.md` describe the actual finite entropy and polynomial statements. The fifteen early auxiliary rows in the original venue record are not the complete inventory. The released source contains the full polynomial development and all named target statements.

All Lean, dependency, build and checker input bytes are unchanged. The historical fresh kernel replay is retained as a check of the full imported declaration environment. The initial reuse of the polynomial object remains disclosed; the source-to-object linkage in `Evidence/source-object/spacing-source-equivalence.json` is labeled separately and is not described as a new Stability source elaboration or a new fresh replay. Its original nonsynthetic source-elaboration trace and matching object bytes are included, without a new Lean run. The observed v1 venue Lean job verified the exact public base source, but this response does not use a formal grade to certify the written group dichotomy.

## 5. Status of the earlier bounded review

The earlier bounded review was part of the submitting project's work. It missed the two statement qualifications above and is not independent evidence for correctness or readiness. A prominent qualification now precedes that historical document, and the claim map no longer presents its no-defect conclusion as current support. The present revision is a concrete repair to written statements, with the finite formal boundary unchanged.
