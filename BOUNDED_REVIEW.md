> **Historical review, qualified by manuscript 1.2.** The conclusion below predates public review `rev-2a51953c3371` and missed the ambient-group adaptedness qualification in the extension comparison and the explicit hypothesis of the return lemma. It is retained as a record of what was examined, not as a current readiness recommendation or independent evidence. The corrections and primary-source check are in `REVIEW_RESPONSE.md` and `Evidence/PRIMARY_SOURCE_CHECK.md`.

# Stability: focused scope and hypothesis decision

13 December 2026. ChatGPT/Codex audit under Willy Nilsson's direction. This is a bounded source review, with no new Lean execution, manuscript changes, submission, or external messages.

## Decision

**No concrete mathematical or measure-hypothesis defect was found in the focused arguments examined. The paper can proceed as a written-proof submission with partial formal support. Its strongest stability and prime-criterion theorems are not theorems of the supplied Lean development.** A claim that `OrbitEntropy` and `SpacedPolynomials` formally establish the whole dichotomy would exceed their statements. The manuscript itself makes the narrower scope clear at lines 55–56 and 440–460.

The audit does not upgrade the paper to fully formal status and does not provide a fresh build result. A standalone submission still needs its own declared target, replay evidence, and exact claim map. The pinned `papers/Stability` directory contains only `paper.tex` and `REVIEW.md`; no separate `FORMAL.md` exists there or at repository root. The relevant formal descriptions are manuscript lines 440–460 and `proof/README.md`.

## Source identity

All repository references are to `WillyNilsson/paper-review` at commit `aec8694f601890141c55b430f49daa37ede489eb`. Line numbers refer to the unchanged fetched files, preserved under `source`.

| File | SHA-256 |
|---|---|
| `papers/Stability/paper.tex` | `37eef05bf4e867f0146a8c3282e8742229bf1dbf63761b3a389ee50757d55c67` |
| `papers/Stability/REVIEW.md` | `db2179ab577beb86ed5d341f5df9c412d1d5e38239a3d2bac929346801ca75a7` |
| `proof/OrbitEntropy.lean` | `979b34ab19ee8df84ad158e40d182ef380b056353484074544d06edab8c30df7` |
| `proof/SpacedPolynomials.lean` | `d86e8608debb585622a6d42a65d6bc98f4c1c9500b6e2f1144cb616f5334af10` |
| `proof/StabilityTarget.lean` | `d8ebedabc15b914f2b03f3d24e1173d7de54a5ada0ed05c59a6652a947e6ed2c` |

The source pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Those pins were read, not executed in this follow-up. The target's `#print axioms` commands are source requests for reports; reading them is not observing their output.

## Hypotheses: the distinctions are correct

**Main statement, paper lines 66–73.** The first alternative quantifies over symmetric adapted laws of finite second moment. The second quantifies over adapted finite-entropy laws and asserts positive *absolute* asymptotic entropy. At line 60, adapted means group generation and nondegenerate means semigroup generation. These meanings are used consistently in the examined proofs.

**Positive direction, lines 109–127 and 222–269.** Group generation is sufficient for the written contradiction argument. Assuming zero entropy, the lazy laws become approximately invariant under every group element, giving `G = SS⁻¹` at lines 116 and 123. Consequently the required kernel element can be written `b = xy⁻¹` with positive words, as used at line 228. The two words have equal action projection; laziness permits equal block lengths. The cube words at line 230 use the abelian quotient to express each lattice direction as a difference of projected positive words. This does not assume semigroup generation of the original walk.

This is different from the strict *relative* entropy conclusion audited in Rates. When the quotient already has positive entropy, equality of total and quotient entropy does not yield approximate invariance under the kernel element. The Rates counterexample has positive total entropy and therefore does not contradict Stability's theorem. No hypothesis transfer from the stronger relative statement should be made in either direction without checking this distinction.

**Conditioning, lines 238–269.** The switches have the same projection. Hence their hidden bits do not alter the projected path, and the unrevealed endpoint information is exactly the entropy of the switch sum. For a fixed pair of switch times, later sites are measured relative to the later position; revealing future data does not fix that absolute position. The intervening independent cube outcomes still give three binomial coordinates. The proof does not condition those coordinates on an endpoint or reuse the same increment as independent noise. The `3/η` occupation bound and the factor-eight finite-box estimate give the stated positive linear lower bound.

**Negative direction, lines 312–368.** The domain lemma uses a symmetric finite-second-moment action walk; this supplies recurrence in rank at most two and centered diffusive confinement in the remaining small-dimensional cases. The extension lemma explicitly requires a nondegenerate law and a symmetric finite-second-moment projection to `Q` at line 345. In the main application, symmetry makes the adapted return law nondegenerate at line 368. The proof is not claiming trivial boundary for every finite-second-moment law.

The split comparison is used in the correct direction. The constructed split law is semigroup generating, by the zero-switch and pure-switch argument at line 351. This matches [Erschler–Frisch, v3, Corollary 4.4](https://arxiv.org/html/2206.11111v3#S4): Liouville for the second, nondegenerate extension implies Liouville for the first when quotient laws and kernel actions agree. Their Remark 4.3 explicitly prohibits generally weakening that comparison hypothesis to group generation.

The drift counterexample at paper lines 415–422 already explains why symmetry/centering cannot simply be dropped: an integer-lamp walk with positive base drift has a nonconstant bounded harmonic function determined by its limiting origin lamp, despite a rank-one multiplier action. No change to the theorem's measure class is indicated by this audit.

## What the actual Lean statements establish

| Source location | Actual conclusion | Not supplied by that declaration |
|---|---|---|
| `OrbitEntropy.lean` 705–729 | A positive unital linear expectation interface, including finite distributions | A general countably supported probability measure's expectation on every real-valued function |
| `OrbitEntropy.lean` 912–950 | An independent mixture model with lattice injection, switch/cube/residual moves, `eps > 0`, `48 eps ≤ eta`, and `eps + eta ≤ 1` | Construction of that model from an arbitrary group random walk |
| `OrbitEntropy.lean` 1122–1128 | For each finite horizon, a lower bound `n eps log(2)/2` for expected switch-sum entropy, assuming a dissociated box and translation by additive automorphisms | Asymptotic group entropy or nontriviality of the Poisson boundary |
| `OrbitEntropy.lean` 1267–1280 | A common Laurent dilation, uniform in horizon and extra model directions, with the finite entropy bound | The prime-filtration, group-extension, linear-group, or finite-index reductions |
| `OrbitEntropy.lean` 1330–1367 | A concrete quotient model with `eta=1/2`, `eps=1/96`, and lower bound `n log(2)/192` | Theorem 1's universal quantification over adapted finite-entropy measures |
| `StabilityTarget.lean` 78–93 | Expanded checks of the concrete witness and the conditional finite model theorem | A target mentioning bounded harmonic functions, Poisson boundary, or the full group dichotomy |

`SpacedPolynomials` supplies the spacing/height result used to construct a dissociated Laurent orbit. That is a substantial formal input, but it does not supply the stochastic or group-theoretic applications. `StabilityTarget.lean` 5–67 expands polynomial and Laurent targets; lines 78–93 expose precisely the narrower entropy targets.

The countable-law issue is explicitly acknowledged in the manuscript at lines 459–460. A countably supported probability law need not define a finite expectation for every real function, so it should not be inserted directly into the formal `Law` structure. The proposed repair is valid at the written level: truncate the residual law in total variation; at fixed horizon `n`, the relevant entropy lies in `[0,n log 2]`, so the expectations converge. The estimate holds for every finite approximation, with the same mixture weights, and passes to the limit at that fixed horizon. The subsequent group-entropy identification and asymptotic limit remain prose. There is no need to assert uniform convergence in the horizon.

## Remaining written bridge and readiness language

The main unformalized chain is concrete: obtain positive switch/cube words from the arbitrary walk; identify conditional group endpoint entropy with the finite random-sum functional; pass from finite to countable residual laws; take the entropy-rate limit; then apply the field, prime-module, extension, finite-index, and triangular-group reductions. These are discussed in the paper rather than silently assumed, and the focused pass did not locate a contradiction in them. A successful build of the two modules alone would not check this chain.

Recommended submission description:

> Written proof of the stability dichotomy and intrinsic prime criterion, supported by Lean formalizations of the finite orbit-entropy estimate and the Laurent spacing theorem. The full random-walk and group-classification statements are not formalized.

No broad rewrite is needed on the hypotheses reviewed. The useful next preparation step is a small standalone target/evidence packet that keeps the above distinction intact, followed by review of the written bridge at its actual scope. This bounded audit is not an end-to-end correctness or novelty certificate.
