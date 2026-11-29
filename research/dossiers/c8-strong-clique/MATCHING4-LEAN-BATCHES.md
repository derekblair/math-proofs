# Matching-four: first large Lean batches

The largest support seed (seed 0) is now checked on the full normalized 2,637-row bank. Its certificate has 53,262 nodes, with 743 kernel-checked packed shards. The proof uses a balanced read-only chart tree and independently proves that chart lookup equals indexing the flattened list. This replaces repeated linear lookup within every verification leaf. The same Lean replay also checks the conditional actual-graph assembly: all remaining concrete support and cap certificates are explicit hypotheses, and the large-cap bound requires none of those cases.

A separate Lean replay covers support charts 1 at caps 6–8, 2 at caps 6–7, and 286 at cap 6. It uses exact cycle cuts, paired stock, and integer and singleton-charge certificates. No multiplicity or solver oracle appears in the Lean statement.

From this directory, run:

```sh
bash matching-support/replay-four-batches-lean.sh atlas0
bash matching-support/replay-four-batches-lean.sh exception0
```

The scripts regenerate the finite input and emit exact kernel source. Append `--emit` to inspect it. Both emitted sources matched the pinned Lean 4.34.1 checks byte for byte. The other support seeds and case batches are not claimed here; the complete matching-four numerical upper bound remains an exact and paper proof, not end-to-end Lean.
