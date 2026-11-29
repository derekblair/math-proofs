# Selective decapsulation in parallel KEMs

This source-only research dossier studies known erasures and separately wrong
component returns in a parallel combiner with independent component keys. It is not
a new KEM standard, a deployment proposal, or a claim about a concrete hash.

- [Combiner and exact helper bounds](COMBINER.md): any t of n component operations
  recover the same pre-key. Up to f<t revealed components preserve its ideal
  secrecy. The exact public helper differs for a key derived from the components
  and a separately chosen key. The full canonical ciphertext is retained and
  bound, including fields whose private operations are skipped.
- [Adaptive classical queries in the QROM](ADAPTIVE-QROM.md): a written proof
  covers adaptive choices of altered ciphertext and profile with quantum access
  to the public combiner random oracle, assuming the stated independent
  ingredient games and fixed exposure set.
- [Adaptive full-key reveals](ADAPTIVE-EXPOSURE.md): a separate written reduction
  replaces fixed exposure by up to f distinct classical read-only key requests
  after the static key handoff, with an explicit binomial loss.
- [Confirmed wrong returns](CONFIRMED-RETURNS.md): with the original genuine
  ciphertext and at least one all-healthy reconstruction subset, the wrapper
  returns the correct key or rejects. Progress is conditional. A separate exact
  zero-error public-information bound characterizes the evaluation-only decoder.

The original four-key ML-KEM-768 example uses three instead of four private operations
and adds 32 helper bytes. It still needs all four ciphertexts and is not a
total-wire improvement or protection against bad values from an available
component.

The confirmed variant uses four private operations and 4,400 bytes, against
4,416 bytes and the same four operations for the matched deterministic
one-error decoder. The 16-byte saving costs up to four candidate hash checks
instead of one and gives up guaranteed progress. These are mathematical wire
counts, not measured runtime or deployment guidance. Neither variant uses real
KEM operations or keys, and no cryptographic priority is claimed.

## Verification and replay

Lean checks finite recoverability intersection, helper arithmetic, sparse
support/mass inequalities, finite adaptive-exposure bookkeeping, and finite
confirmation safety, covering, and cost checks. The entropy proofs, affine
construction, QROM channel proof, progress bounds, and security reductions are
written mathematics, not Lean-formalized. Exact Python controls are
synthetic, with no crypto or network calls. No coherent decapsulation,
prechallenge combined decapsulation, real implementation, or repository-wide
build integration is claimed.

The dossier uses its own Lean 4.27.0 toolchain and compatible pinned Mathlib,
separate from the repository's main Lean project. With Elan/Lake and Python 3:

```sh
cd research/pq-selective-decapsulation
lake update
lake exe cache get
./replay.sh
```

With the same toolchain and built dependencies already installed, a direct
`LEAN_BIN` executable with the corresponding `LEAN_PATH` also works.
`./replay.sh` was validated against exactly that pinned compiler and cache.
Network provisioning of a new installation was not part of that replay.
