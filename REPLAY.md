# Replay instructions

## Pinned project

Run the formal commands in `Proof`, using Lean 4.33.1. `lakefile.toml` pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`, and the committed manifest pins its dependencies. The project modules are `SpacedPolynomials`, `OrbitEntropy`, `StabilityTarget`, and the default root `LiouvilleStability`. The root imports the statement target and both mathematical modules.

In a clean checkout with the pinned Lean toolchain installed:

```sh
cd Proof
lake exe cache get
lake build
lake env lean StabilityTarget.lean
```

The cache and build commands may download dependencies and compile code. The last command prints the requested axiom reports again. The expanded targets are named in `CLAIM_MAP.md`.

## Kernel replay

After the build, replay the target and its import closure with the pinned toolchain's `leanchecker`:

```sh
cd Proof
lake env leanchecker --fresh -v LiouvilleStability
```

This is the strongest local replay described here: `--fresh` rechecks the imported declaration environment instead of trusting already loaded compiled declarations. It can require appreciable memory and time. Run one such process at a time.

For a narrower check that trusts imported Mathlib objects, each project module can instead be replayed separately:

```sh
cd Proof
lake env leanchecker SpacedPolynomials
lake env leanchecker OrbitEntropy
lake env leanchecker StabilityTarget
lake env leanchecker LiouvilleStability
```

The narrower result must be described as a module replay, not as the fresh replay above. The status file distinguishes what was actually run. Local logs do not establish that the venue executed either procedure.

## Manuscript and package integrity

The manuscript uses standard LaTeX packages. From `Manuscript`, run `pdflatex source.tex` twice, or build with a compatible LaTeX engine. The PDF is a presentation of the written proof; compilation of the PDF is not mathematical verification.

From the repository root, `python3 verify.py` performs a read-only check of the committed release file hashes and formal-project contract. It requires Python 3.11 or later and only its standard library. The root `certxiv.json` requests that check and selects the `Proof` Lean project. This integrity check neither runs Lean nor proves any mathematical claim.
