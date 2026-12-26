# Complete stable leaf-parent cutoff at n−14

For every n≥27, an oriented n-vertex tree having a leaf whose parent
has at least n−14 incident arcs opposite the leaf edge embeds into
every tournament on 2n−3 vertices. The [proof](PROOF.md) accounts for
all 200,266,504 qualifying stable classes at each n, modulo isomorphism
and global reversal, of which 161,950,107 are strict deficit-14 classes.
The proof uses prior verified thresholds through n−13, rooted-type
counting, median-order placements, and exact adaptive certificates.

Run `bash replay.sh` for all arithmetic, adaptive and source checks,
or `bash replay.sh --fresh` to regenerate the native census, the
literal residual and its certificates from scratch. The replay needs
Python 3, Node.js, and GNU coreutils, plus a C++20 compiler for the full
native reconstruction. [Dependencies](DEPENDENCIES.md) identify which
results are reused. No result at n=26, unrestricted Sumner conclusion,
or end-to-end Lean verification is claimed.

The [Lean supplement](lean/REPLACEMENT.md) verifies the abstract
queue replacement bound used by structural substitution. Its prerequisite
is the [pinned MedianQueue module](https://github.com/derekblair/math-proofs/blob/aaccecc2db4912cc2c6ecd58e281b3ee28d2409b/research/sumner-median-queue-lean/MedianQueue.lean).
The embedding proof and geometric prerequisites are not formalized.
