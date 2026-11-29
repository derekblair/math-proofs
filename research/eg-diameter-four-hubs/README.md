# Erdős–Gyárfás: diameter-four graphs with one or two exceptional degrees

All graphs here are finite connected simple graphs of diameter at most four, and triangles are allowed. A dyadic cycle is a simple cycle whose length is a power of two.

| Degree profile | Conclusion | Source and scope |
|---|---|---|
| One vertex of degree greater than three, all others cubic | A dyadic cycle; at order greater than 40, a (C_4) or (C_8) | [Single hub](single-hub/README.md). The radius-three branch is an elementary written proof without an ambient diameter assumption. |
| Exactly two degree-four vertices, all others cubic | A dyadic cycle | [Two degree-four hubs](two-degree-four/README.md). Adjacent hubs use the prior cubic bound. |
| Exactly one degree-four and one degree-five vertex, all others cubic | A (C_4) or (C_8) at order at least 43 | [Mixed hubs](mixed-hubs/PROOF.md), with [order 43 continuation](mixed-hubs/N43-PROOF.md). Order 41 is the remaining gate beyond the cited prior order-40 theorem. |

The main results are **written proofs with exact C++17 replay**, not end-to-end Lean formalizations. Lean checks only the auxiliary counting and rim-saturation lemmas described in the subdirectories. We use the prior order-40 and cubic order-48 verification of [Theorem 5.1](https://arxiv.org/html/2609.28594v1#S5) where indicated, without replaying that external computation. This dossier does not claim to resolve the general conjecture or establish historical priority.

## Replay

From the repository root, run:

```sh
bash research/eg-diameter-four-hubs/replay.sh
```

The runner uses Bash, a C++17 compiler (`CXX`, default `g++`), and standard `sha256sum` and `cmp` utilities. It checks the source manifests and checks the rebuilt programs' complete stdout against the expected SHA-256 digests (or literal output for the mixed profile). No generated executables are committed.

For the optional auxiliary proofs, set `LEAN` to the Lean 4.27.0 executable. To additionally check the rim-saturation lemma, set `MATHLIB_DIR` to a built checkout of the revision in [single-hub/MATHLIB-REVISION.txt](single-hub/MATHLIB-REVISION.txt). The dossier is separate from the repository's main Lean build and does not change its toolchain.
