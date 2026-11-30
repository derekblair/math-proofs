# Kernel-checked domination and degree bounds

`RootDomination.lean` formalizes the general finite-tournament
inequality from the written reduction. If every subset of size at
most t has a common out-neighbor outside it, then
`2^(t+1) <= |B|+1`. If all induced out-degrees in B are at most D,
then `|B| <= 2D+1`. The file derives the incompatible S3/cap-six
and S4/order-at-most-26 cases exactly.

The proof uses finite indicator sums, one low-outdegree vertex
from equal in/out totals, and induction passing to its
out-neighborhood. No native decision procedure is used.
This does not formalize the leaf-extension reduction from
unavoidability, the near-sink forest embeddings, or the unknown
13-vertex core premise.

Replay with Lean 4.27.0 and Mathlib commit
`a3a10db0e9d66acbebf76c5e6a135066525ac900`, in a compatible project:

```sh
sha256sum -c LEAN.sha256
lake env lean RootDomination.lean
```

The five reported theorems use only propext, Classical.choice,
and Quot.sound. The captured output is in LEAN.log.
