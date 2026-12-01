# The sharp order-18 case of Sumner's conjecture

Every tournament on 34 vertices contains every orientation of every 18-vertex tree. The cyclic regular tournament on 33 vertices omits the 18-vertex out-star, so 34 is sharp.

The [proof map](PROOF.md) uses direct arguments for the smallest and largest leaf strata and a deterministic certificate check for the rest. The independent signed-tree census counts 2,851,023,191 reversal classes; an assignment and reduction ledger accounts for all middle strata, including eight visibly recorded certificate misses closed by separate Hall arguments.

```sh
sha256sum -c SOURCE.sha256
bash replay-all.sh /path/to/new-replay-directory
```

No Lean formalization or exhaustive novelty claim. The result treats order 18 only. A small number of proper-subtree capacity authorities are pinned at earlier immutable revisions, itemized in [CAPS.md](CAPS.md); the computational runner itself does not need network access.
