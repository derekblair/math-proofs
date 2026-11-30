# Complete stable leaf-parent cutoff at n−13

The [main theorem and proof](PROOF.md) show that for every n≥25, any
oriented tree on n vertices whose leaf parent has at least n−13 arcs
opposite that leaf edge embeds into every tournament on 2n−3 vertices.
There are exactly 38,316,397 such stable classes up to isomorphism and
overall reversal. The proof accounts for all of them.

This is a stronger host bound within this leaf-parent subclass only. It
is not the unrestricted Sumner conjecture, an order-24 theorem, or an
end-to-end Lean proof. The exact integer/certificate replay is separate
from the written median-order embedding and stable transfer arguments.

Run `bash replay.sh` for the exact proof-accounting and adaptive checks,
or `bash replay.sh --fresh` to regenerate every grouped census and the
final 1,454 literal cases as well. The latter needs C++20 in addition to
Python 3, Node.js and GNU coreutils. Checksummed ASCII chunks preserve
the original complete source archive.
