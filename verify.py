#!/usr/bin/env python3
"""Read-only release integrity check; mathematical verification is handled by Lean."""

import hashlib
import json
from pathlib import Path
import sys
import tomllib


ROOT = Path(__file__).resolve().parent
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
TARGETS = {
    "ordinary_spacing_expanded",
    "ordinary_height_expanded",
    "laurent_spacing_iff_expanded",
    "simultaneous_flat_witness_expanded",
    "laurent_height_expanded",
    "concrete_entropy_expanded",
    "finite_entropy_expanded",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    manifest = json.loads((ROOT / "Evidence/source-hashes.json").read_text())
    files = manifest["files"]
    require(len(files) >= 10, "incomplete release hash manifest")
    for relative, expected in files.items():
        path = (ROOT / relative).resolve()
        require(path.is_relative_to(ROOT), f"invalid manifest path: {relative}")
        data = path.read_bytes()
        require(len(data) == expected["bytes"], f"size mismatch: {relative}")
        require(hashlib.sha256(data).hexdigest() == expected["sha256"],
                f"hash mismatch: {relative}")
    original = json.loads((ROOT / "BASE_PROVENANCE.json").read_text())
    original_hashes = {item["local_path"]: item["sha256"] for item in original["files"]}
    for module in ("OrbitEntropy", "SpacedPolynomials"):
        data = (ROOT / f"Proof/{module}.lean").read_bytes()
        require(hashlib.sha256(data).hexdigest() == original_hashes[f"source/proof/{module}.lean"],
                f"core module differs from the reviewed original: {module}")
    project = tomllib.loads((ROOT / "Proof/lakefile.toml").read_text())
    require(project["defaultTargets"] == ["LiouvilleStability"], "wrong default target")
    require({item["name"] for item in project["lean_lib"]} ==
            {"SpacedPolynomials", "OrbitEntropy", "StabilityTarget", "LiouvilleStability"},
            "wrong module inventory")
    require((ROOT / "Proof/LiouvilleStability.lean").read_text().startswith("import StabilityTarget\n"),
            "wrong root import")
    require(project["require"][0]["name"] == "mathlib" and
            project["require"][0]["rev"] == PIN, "wrong Mathlib pin")
    require((ROOT / "Proof/lean-toolchain").read_text().strip() ==
            "leanprover/lean4:v4.33.1", "wrong Lean toolchain")
    source = (ROOT / "Proof/StabilityTarget.lean").read_text()
    require(source.startswith("import OrbitEntropy\n"), "wrong target import")
    for name in TARGETS:
        require(source.count("theorem " + name) == 1, f"missing or repeated target: {name}")
        require(source.count("#print axioms " + name) == 1, f"missing axiom report: {name}")
    require(source.count("#print axioms ") == 40, "unexpected axiom-report count")
    print(f"PASS: {len(files)} release files match their hashes; four pinned modules and seven named targets present.")
    print("This integrity check does not execute Lean or establish a mathematical theorem.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        raise SystemExit(1)
