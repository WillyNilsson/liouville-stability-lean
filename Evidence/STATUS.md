# Manuscript 1.2 evidence update

The proof/build/check input bytes are unchanged from public v1 source `abcc64c4dd85fe3981962fb54f39e80a3387527e`. No Lean elaboration or kernel replay was run for this prose revision. The historical results below and their raw files are preserved.

`source-object/spacing-source-equivalence.json` links the exact released polynomial source to its actual earlier companion elaboration: a nonsynthetic Lake trace, the original successful build log, matching source and dependency pins, and byte-identical origin/reused objects. The copied original records are unchanged. This establishes the source/object connection without relabeling reuse as a new run.

`venue-v1-record.json` records the public v1 Lean job `job-cfb7a1f99edf`, verified at the exact base commit with earned TCB-0. The Python check also passed. This is evidence for the finite formal package at v1, not a certificate for the written group dichotomy or a receipt for v2. The public v1 review's written-statement objections are addressed in `REVIEW_RESPONSE.md`.

`manuscript-v1.2.json` records the rebuilt PDF and visual inspection. `revision-v1.2-identity.json` records the unchanged proof/build/check inputs. The bounded second-agent mathematical review retains the actual draft hash it examined; the later changes add citation locators and attribution qualifications.

---

## Historical local gate for version 1.1

# Observed verification status

13 December 2026. Local source elaboration, the forty requested axiom reports, and the complete imported declaration environment's fresh kernel replay have passed.

| Check | Observed result |
|---|---|
| `OrbitEntropy.lean` source elaboration | Passed, 13.761 s; peak child RSS 3,608,480 KiB. |
| `StabilityTarget.lean` source elaboration | Passed, 8.663 s; peak child RSS 3,443,440 KiB. |
| `LiouvilleStability.lean` root elaboration | Passed, 4.736 s; peak child RSS 3,359,056 KiB. |
| Forty requested axiom reports | Passed; every report uses only `propext`, `Classical.choice`, and `Quot.sound`. |
| Whole-graph `leanchecker --fresh -v LiouvilleStability` | Passed, 467.312 s; peak child RSS 3,496,884 KiB; all four project modules and their imported environment included. |
| Replay input stability | Passed; four Lean source files, lakefile, manifest and toolchain hashes were unchanged before and after the command. |
| Pinned dependency source checks | All nine dependency revisions match the manifest; tracked sources have no diff. |
| Venue replay | Not asserted by this package. |

Both mathematical source modules match the pinned reviewed originals byte for byte. The initial `SpacedPolynomials` object was reused from the prior successful build of that identical source, as recorded in `reused-spacing-object.json`; it is not presented as a newly elaborated source file. The successful fresh replay subsequently rechecked the root's complete imported declaration environment. Pinned Mathlib compiled objects were used for source elaboration; rebuilding all Mathlib source from scratch was not part of this gate.

The raw command logs, source hashes and process measurements are preserved in this directory. The kernel result comes from the actual completed command, not a copied receipt. The historical bounded review was a source-only pass; its execution limits describe that earlier pass. The full group dichotomy, prime criterion, finite-to-countable approximation and random-walk reductions remain written proofs.
