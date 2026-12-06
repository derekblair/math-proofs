# Matching four: kernel verification checkpoints

This is a partial formalization of the [matching-four upper proof](MATCHING4-PAIRED-STOCK.md). It leaves both coverage of the remaining support seeds and the complete per-chart upper calculation open in Lean. The exact solver-free replay still covers every case independently of the Lean pilots.

- `C8GraphPairedStocks.lean` counts actual edges from the support incidence bound and the paired room of each matched edge. Its maximum-matching version derives the support cover and the opposite-neighbor identity itself.
- `C8PairedMaskBank.lean` derives the set of admissible contacts of any actual exterior vertex from checked support paths.
- `C8PairedDomainSplit.lean` branches on whether a contact type occurs. In the positive branch, every other type with a checked eight-cycle against the pivot is absent. In the negative branch, the pivot is absent.
- `C8PairedStockGrowth.lean` checks the stable contact bank and the growth bound above cap eight.
- `C8SingletonRootClique.lean` verifies the forced-bridge contact reduction on actual graphs, conditional on the concrete cycle and clique-stock data.
- `C8MatchingFourAtlasCore.lean` transports a checked normalized atlas to actual graph vertices, preserving matched pairs and their endpoint set. The seed 8 and seed 14 certificates are checked against the full 2,637-row bank. This does not check the other 13 seed certificates.

The clean early-cut replay regenerates the ambient bank, generates a compact proof dependency graph instead of enumerating every maximal domain, and independently checks all 1,427 nodes. Among the 33 non-hairy scopes not covered directly by paired stock, the dependency graph uses 697 splits, 704 paired leaves, 20 dual leaves, five charged leaves, and one forced-singleton leaf. Each split has explicit eight-cycle witnesses. This is exact computation, not a complete Lean certificate.

From this directory:

```sh
bash matching-support/replay.sh --matching-four-early-cuts
bash matching-support/replay-four-pilots-lean.sh atlas
bash matching-support/replay-four-pilots-lean.sh stock
```

The Lean commands use Lean 4.34.1 and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. Set `LEAN_PATH` as needed for the pinned Mathlib build. Append `--emit` to either Lean command to inspect the exact supplied source. The individual modules have been replayed in dependency order as composed Lean input; a separate import build has not been run.
