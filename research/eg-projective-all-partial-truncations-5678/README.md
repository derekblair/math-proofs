# Erdős–Gyárfás on projective 5–8 cubic cores

[Theorem, written proof and exact source](PROOF.md): any vertex-by-vertex partial triangle truncation of a polyhedrally embedded cubic core in the real projective plane whose original facial lengths lie in 5–8 has an 8-, 16-, or 32-cycle. This is the entire named bounded-face family, not the general conjecture.

This packet discharges the remaining facial-octagon case of the [pinned localization and transition proof](https://github.com/derekblair/math-proofs/tree/bc35efec0de30b7dc42f9df5080724c2257dd61d/research/eg-projective-no-facial-transition-closure/). Reproduce the new finite stage with `bash check.sh` and compare it to [REPLAY.log](REPLAY.log). The proof identifies the preceding cases and exact prerequisites. The computation is not a Lean proof.

For context, the [published cubic planar theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i2p7) concerns planar embeddings, while the [projective large-edge-width theorem](https://arxiv.org/abs/2610.26403) allows larger faces but requires large edge-width. Our facial-length hypothesis is different and uses no width threshold. No priority claim is made.
