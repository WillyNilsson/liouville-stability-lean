# SpacedPolynomials source-to-object provenance

13 December 2026. Bounded follow-up to the Stability source-binding question.

The original Stability preparation reused a compiled `SpacedPolynomials` object.
That fact remains recorded in `Evidence/reused-spacing-object.json`; it is not
relabelled as a new Stability source elaboration. The separate complete
`LiouvilleStability` fresh kernel replay is retained unchanged.

The current follow-up establishes the missing explicit provenance connection:

1. The current Stability source, its version-1.1 source and the companion Spacing
   source are byte-identical. Their SHA-256 is
   `d86e8608debb585622a6d42a65d6bc98f4c1c9500b6e2f1144cb616f5334af10`.
2. The companion's original source inventory records that same hash. Its retained
   **nonsynthetic** Lake trace records the actual Lean 4.33.1 command elaborating
   that source into `SpacedPolynomials.olean`, with no extra module arguments.
   The unchanged build log records `Built SpacedPolynomials (12s)` and successful
   completion. This was an actual source elaboration, using pinned dependency
   objects; it was not merely an imported-object kernel check.
3. The resulting companion object and Stability's initially reused object are
   byte-identical, with SHA-256
   `885d821c5aed67add5ba2bc8309bcea24fd14025a2aa57a8007d59ba3fbf92cc`.
   This is exactly the object hash in the original reuse record.
4. The toolchain files and all nine dependency name/URL/revision pins agree.
   Stability's subsequent whole-import fresh replay records this same source
   hash and an exit-zero result in 467.312 seconds.

The JSON receipt contains the original elaboration command, exact comparisons
and hashes of the unchanged copied evidence. The `spacing-original-*` files are
historical receipts, preserved byte for byte. The original source inventory also
contains hashes for the companion's then-current manuscript; those entries are
historical and do not describe the current Stability manuscript.

The existing source elaboration already covers these exact bytes, so this
follow-up did **not** run Lean or repeat a kernel replay. It changes no proof
input or compiled object. It establishes the source/object provenance connection
without expanding the formal scope beyond the finite polynomial and orbit-entropy
targets. The group-level dichotomy, generation arguments and prime criterion
remain written mathematics.
