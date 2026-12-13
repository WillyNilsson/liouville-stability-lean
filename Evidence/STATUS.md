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
