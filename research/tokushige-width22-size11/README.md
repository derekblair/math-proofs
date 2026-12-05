# Width 22: the one-eleven branch is excluded

With the inherited pair-bin and irreducible-atlas bounds, a width-22 five-row ternary array having a size-eleven difference bin cannot be a counterexample to neutral-block deletion. All 45,695 keys across retained widths 11×6 through 11×10 are checked. A literal neutral six resolves 149,600,432 of 149,600,892 retained-pair records. Both exact terminal implementations resolve all 460 remaining prefixes at the **new hidden width five**, classifying 52,140,392 search records and leaving zero unresolved. Records need not be distinct admissible arrays.

The [earlier width-23 branch](https://github.com/derekblair/math-proofs/pull/300) used a hidden width of six in the only residual family. Its hidden completion does not transfer and was not reused here. The width-22 no-eleven branch remains open, so cutoff 64 is unchanged. This is a bounded computer-assisted result, not Lean verification.

Archive SHA-256: `46dbbade3b7b31db02bb305b3af45cec116638d58509248089827f28e7bd62a4`. Extract alongside the cited frozen atlases, verify `sha256sum -c SOURCE.sha256`, and run `bash toku22-size11-root/replay-cold.sh`. The complete exact audit compares every retained-key cardinality, residue row identity and both terminal stats; `PROOF.md` explains the independent difference-key derivation and its prerequisites.
