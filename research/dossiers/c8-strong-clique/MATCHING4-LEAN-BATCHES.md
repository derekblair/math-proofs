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

## All 33 exceptional chart/cap checks

The first five exception batches cover all 33 finite exceptions to the
regular paired-stock route. The statements count edges of actual graphs,
not just numeric inequalities. The hairy chart is handled separately by
the previously checked geometric bound. The regular chart banks and final
unrestricted theorem still need complete kernel replay.

| Replay mode | Case count | SHA-256 of the exact Lean input |
| --- | ---: | --- |
| exception0 | 6 | `088ca8845e912d4ea4acb4ea34b2f6af98ed6b5fb4498f6966ce3e74acdbae78` |
| exception1 | 9 | `6303525e3ad31ce5d6fd356cfa2d6aa57cd0fbf284f2a5aed8f346fd00ffe5d4` |
| exception2 | 6 | `a0c027f2329a626060aaaf85cc8659401cc7a024f634a566f26b6844b15ce5be` |
| exception3 | 6 | `7f6a192fe2299cc46918c0039a1adea9eb38a3bd5000c69268d04d10056761c4` |
| exception4 | 6 | `3a2aa6f0bff53fa73c5de027481b3198c038550abd82dff7c6d0851ab1af6911` |

Use `bash matching-support/replay-four-batches-lean.sh exceptionN`,
with N from 0 through 4. All five inputs checked in Lean 4.34.1.

## Further normalized-support seeds

The portable replays below verified these additional support seeds.
Seed 8 has earlier coverage in a combined run; it is not claimed by this
table. The per-seed digests below match the individual `--emit` command.

| Seed | Certificate nodes | Kernel shards | SHA-256 of the exact Lean input |
| --- | ---: | ---: | --- |
| 5 | 8,363 | 130 | `2385342245b83e4621b21618e503e69c9a666b7c011165e61d395fc9ffd81426` |
| 6 | 12,171 | 172 | `ed650bf52728b0d812116da5d36b8286bd1fae2d33fcbf628762013169609c47` |
| 7 | 25,403 | 316 | `1408faa3dadc13b1c69b92007a22253960125c8b1a2b36e84695f222330c530d` |
| 9 | 23,663 | 302 | `d36905471325c42481634f66d7e4d008ac66fb055d931bf044128d88ecc605d0` |
| 10 | 10,057 | 145 | `840ed0804e2451e717bf3388abfdb57a3a13c8a3cf1ec272a4dec19c9ed8af46` |
| 11 | 11,053 | 168 | `5906dc65c5a3ed2937b763978f303a1a4cebcaf683f508e8260da8b9269c765f` |
| 12 | 10,871 | 168 | `82ab2ca845aa2523ce32ff22dcb84fa22503af0fe45a7e45cc55c8857d3114ad` |

## All 15 support seed certificates checked

The portable runs for seeds 8, 13, and 14 also passed in Lean 4.34.1.
This completes the **separate** checks of all 15 support seeds against
the same 2,637-row chart bank. The recorded proof axioms are only
`propext`, `Classical.choice`, and `Quot.sound`.

| Seed | SHA-256 of the exact Lean input |
| --- | --- |
| 8 | `d3c90d208966a9da4cb9bc82a020aeff3eb7137ca8ef1be0b9d1d3f2a811f20c` |
| 13 | `bc7e7c64d41a935a2e10c48dd40b60f89a77d7171fe6290bc5d48e63cd67f289` |
| 14 | `08b298029cce2e5b4103ce33d7ab9a50f8f41f66c2e5ed91f982b2c304e47c68` |

This does not complete the ordinary cap certificates or the proof that
combines both certificate families into one unconditional upper bound.

## Checked routing and ordinary stock pilots

The first 72 charts and a disjoint larger pilot (chart indices 288–431)
now pass regular paired-stock kernel replay. The first run also checks
the fallback routing rule for every chart in the first batch: each
unflagged cap needs either a certified oversized support row or a
literal graph match in the separately proved exception table. The
generic theorem turns this routing check and the relevant actual-graph
exception bounds into the proper cap conclusion. The later caps use a
checked anchor at eight or nine; the row degrees and cycle witnesses are
checked before the stock comparison.

| Mode | Kernel scope | SHA-256 of exact Lean input |
| --- | --- | --- |
| `route-pilot` | charts 0–71, regular arithmetic and routing | `124b4033488e101af00853301c7b6da76ad30b07e79842bf70c69634b7bcad85` |
| `stock-shards` | charts 288–431, regular arithmetic in 12 groups | `4ebee2be616ed8e7995d0d42637051a667fdf0a54cb26ab00008b6bbffaf5a0a` |

Run `bash matching-support/replay-four-regular.sh MODE`; append
`--emit` to compare the source hash. Use the repository's pinned Lean
and Mathlib, and a C++17 compiler and Python 3 for finite input
generation. No external optimizer or `native_decide` is used.
The pilot does not turn all 2,637 charts into a single checked upper
bound. The full bank and chart-alignment proof remain to be assembled.
