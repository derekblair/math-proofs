# Explicit near-dyadic exact-order cutoff at 384

The [proof](proof.md) establishes $g(3\cdot2^a)<g(2^{a+2})$ for every integer $a\ge384$. The [1024 step](cutoff-1024/proof.md) retains the joint presentation data and sharpens the quadratic costs; the [512 step](cutoff-512/proof.md) adds adaptive rank bands; the final step takes the exact minimum of two valid presentation-map bounds before maximizing the cubic cost. These are complete proofs of the stated explicit tails, building on [the 4096 proof](../erdos1160-explicit-full-tail-2pow12/README.md) and its structural dependencies. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) already establishes the eventual comparison.

Together with the exact finite prefix through exponent 45, the open interval in this near-dyadic slice is now $46\le a<384$. This is not a proof of that interval, the cumulative version, or full Erdős #1160. No publication-priority or Lean claim.

Run `sh run-cold-check.sh` with Python 3 to verify pinned bytes and regenerate all three rational checks. They enclose continuous arithmetic ranges, not point samples, and do not re-prove the structural group lemmas or enumerate groups.
