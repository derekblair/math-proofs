# Selective decapsulation in parallel KEMs

This source-only research dossier studies known erasures of private decapsulation
operations in a parallel combiner with independent component keys. It is not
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

The four-key ML-KEM-768 example uses three instead of four private operations
and adds 32 helper bytes. It still needs all four ciphertexts and is not a
total-wire improvement or protection against bad values from an available
component. It does not use any real KEM operation or real keys.

## Verification and replay

Lean checks finite recoverability intersection, helper arithmetic, sparse
support/mass inequalities, and finite adaptive-exposure bookkeeping. The
entropy proof, affine construction, QROM channel proof and security reductions
are written mathematics, not Lean-formalized. Exact Python controls are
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
