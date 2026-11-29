# Matching-four: first large Lean batches

The largest support seed (seed 0) is now checked on the full normalized 2,637-row bank. Its certificate has 53,262 nodes, with 743 kernel-checked packed shards. The proof uses a balanced read-only chart tree and independently proves that chart lookup equals indexing the flattened list. This replaces repeated linear lookup within every verification leaf. The same Lean replay also checks the conditional actual-graph assembly: all remaining concrete support and cap certificates are explicit hypotheses, and the large-cap bound requires none of those cases.

A separate Lean replay covers support charts 1 at caps 6–8, 2 at caps 6–7, and 286 at cap 6. It uses exact cycle cuts, paired stock, and integer and singleton-charge certificates. No multiplicity or solver oracle appears in the Lean statement.

From this directory, run:

```sh
bash matching-support/replay-four-batches-lean.sh atlas0
bash matching-support/replay-four-batches-lean.sh exception0
```

The scripts regenerate the finite input and emit exact kernel source. Append `--emit` to inspect it. Both emitted sources matched the pinned Lean 4.34.1 checks byte for byte. The other support seeds and case batches are not claimed here; the complete matching-four numerical upper bound remains an exact and paper proof, not end-to-end Lean.

## Four more normalized support seeds

Seeds 1 through 4 now pass the balanced-tree kernel check. The following are
SHA-256 hashes of the exact complete Lean inputs used, including shared code.

| Seed | Certificate nodes | Kernel shards | Lean input SHA-256 |
| --- | ---: | ---: | --- |
| 1 | 38,405 | 540 | `cd834b283a8f632871d37372985d7b9eb2d44851a5f3a3464a818f7ee2e9895d` |
| 2 | 20,541 | 280 | `3b2431e94b32a1a271627422bf8867606c3320279b016e44ac5a30449d826972` |
| 3 | 22,403 | 293 | `9776b07f552484eddcccfdb7080c0eb1ae05156a945b35e7392f58cc23db0112` |
| 4 | 31,731 | 422 | `73c9740ed153a6802d7456a1e37cc4b42e4827c50d4c4f69324f7242cd1702de` |

Reproduce individual certificates with
`bash matching-support/replay-four-batches-lean.sh atlasN`, substituting the
seed number for `N`. The byte hashes for 2 and 3 are for that command's
`--emit` form. The inputs used to check 1 and 4 included an additional
checked seed as a shared prefix, so their full-file hashes differ from the
single-seed command. The theorem axioms are `propext`, `Classical.choice`,
and `Quot.sound`. This adds atlas coverage, not new cap inequalities; the
matching-four upper bound still needs the remaining concrete certificates.
