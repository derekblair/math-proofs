# Exact limits for split-oracle confirmation

[The proof](PROOF.md) fixes the honest-sender, opaque received-word model and
the existing split-output ideal oracle. In that model with a universal
no-wrong-key requirement, any successful receiver must make at least as many oracle
queries as there are distinct feasible pre-keys, even with coherent access.
For the four-arm example, the exact fixed-fault rejection probability needs
at least 130 tag bits for a 2⁻¹²⁸ target, or 17 bytes if byte-aligned. This is
not a bound on adaptive-fault rejection or a KEM or QROM security claim.

The separate uniform nonzero-error experiment shows an exact optimum for a
different deterministic tag class. It does not transfer to active faults.
Neither result concerns a deployment, concrete hash, or practical security
of ML-KEM.

With the [parent dossier's](../README.md) pinned Lean and Mathlib setup,
run `./replay.sh` from this folder. An already installed matching cache works
with the parent instructions' `LEAN_BIN` and `LEAN_PATH`. The Lean check
covers the finite-difference lemma and integer threshold comparisons.
The oracle, probability and field reductions are written proofs with exact
synthetic Python controls.
