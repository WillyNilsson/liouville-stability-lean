# Stability 1.2: bounded source review of the generation correction

13 December 2026. Review by a second ChatGPT/Codex agent under Willy Nilsson's
direction. This was a source-only mathematical check, with no Lean run, edits to
the manuscript/proof inputs, or independent human review.

## Reviewed source and decision

The reviewed manuscript draft was `Manuscript/source.tex`, SHA-256
`b097b5cb92e649b0dfb5d5c9bbd98e0cb1e7d8018856515f2f96ade8b2dfcf17`.
The review covers the abstract's branch distinction, the prime-test setup,
adaptedness and first return, the extension-comparison statement and example,
and the uses of that comparison in the layer argument. Later citation/evidence
prose or layout changes are not a new mathematical review.

**No concrete mathematical defect was found in those corrections.** The added
hypotheses make the written comparison agree with the manuscript's ambient-group
meaning of Liouville; they do not require narrowing Theorem 1's positive-entropy
class from group generation to semigroup generation.

## Primary comparison source

The local Erschler–Frisch arXiv:2206.11111v3 PDF has SHA-256
`fd28152b196716bf765664af001a80224297f0fdc2acd451e529af75b2bf8814`.
I read the definition on pages 6–7 and Theorem 4.1, Remark 4.3 and Corollary 4.4
on pages 13–14. The source defines adaptedness by group generation, distinguishes
semigroup generation, and describes harmonic functions on the subgroup generated
by the support. Its comparison requires the second law to generate its ambient
group as a semigroup. The manuscript's citation and added restrictions match
these passages. Primary source: https://arxiv.org/pdf/2206.11111v3.

## Findings

- Requiring the first law to be adapted identifies the source's generated
  subgroup with the first ambient group. The second-law semigroup hypothesis
  remains separate and is retained.
- The new example on Z is valid: the uniform law on {-2,2} leaves parity
  invariant and is not adapted to Z, whereas the simple {-1,1} law is
  semigroup-generating and Liouville. Both project to the trivial quotient.
  The former is Liouville on its generated subgroup 2Z, which explains the
  convention difference without contradicting the cited comparison.
- For a finite-index subgroup, adaptedness gives transitivity on the finite
  coset set. Each inverse permutation is a positive power, so the positive
  semigroup also acts transitively. The first-return coset argument and the
  displayed Schreier-loop identity consequently establish adaptedness of the
  return law. The stated finite-entropy, symmetry and moment deductions retain
  their actual hypotheses.
- Every use of the extension comparison has the stronger first-law
  nondegeneracy. Quotient laws remain nondegenerate. In the split model, zero
  switches give pure quotient moves, and the pure switches together with these
  moves generate the intended module extension as a semigroup.
- The nonamenable branch is correctly separate. Assuming zero entropy for an
  adapted finite-entropy law, the lazy laws become approximately invariant
  under support generators, then their inverses and products. Approximate
  invariance under the whole group forces amenability. The same zero-entropy
  argument gives G=SS^{-1}, supplying the positive-word differences used by the
  dissociated-orbit transfer. No semigroup assumption on the original law is
  needed for that absolute positive-entropy contradiction.
- The revised abstract and Theorem 2 apply the prime criterion only after the
  finite-index nilpotent-by-abelian reduction. Nonamenable linear groups enter
  the positive-entropy branch independently. Theorem 1's original law classes
  are preserved.

This check is not an end-to-end reconstruction of the paper, a new audit of all
cited results, a priority determination, or a formal proof of the group theorem.
The full Liouville dichotomy and prime criterion remain written; the supplied
Lean targets establish finite orbit entropy and their polynomial inputs.
