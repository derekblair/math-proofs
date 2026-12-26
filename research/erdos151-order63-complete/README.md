# K4-free Erdős #151, order 63

**Theorem.** If H(63) ≤ 13, every 63-vertex K₄-free graph
contains an ambient-free set of size H(63): it contains no triangle and
no edge that is in no triangle in the original graph. Equivalently, the
graph has a clique transversal of size at most 63 − H(63).
The theorem is conditional on this numerical range, not a claim that
H(63) = 13 is a known exact Ramsey fact. Together with the other results in
this PR, only orders 61 and 62 remain in the K4-free H(n) = 13 band.

## Proof map

For H(63) ≤ 12, use the [corrected finite-band proof](../erdos151-corrected-finite-band/README.md).
For H(63) = 13, an open neighborhood of size at least 13 settles the
high-degree case. A good edge coloring (neither color has a triangle) settles
the colorable case by augmenting one color with the original graph's lone
edges, then taking an independent set of size 13 in the resulting triangle-free
graph. Otherwise select an edge-minimal triangle-Ramsey core in the K₄-free
host of maximum degree 12.

- [PROOF.md](PROOF.md) uses the order-64 [48-residual transfer](../erdos151-order64-complete/ORDER64.md)
  and a one-anchor 56-residual count. It excludes ambient codegree at least
  five on a core edge and reduces remaining cores to the exact mixed
  codegrees 2, 3 and 4, with each high-edge endpoint's F-degree at most 10.
- [MIXED_FINISH.md](MIXED_FINISH.md) applies exact, safe local deletions and
  counts charges globally. It then couples the four shared vertices on
  both sides of any codegree-four F-edge. The unique surviving link forces
  incompatible adjacencies on two degree-two marks.
- The [Lean lemma](Charge.lean) checks the global charge-balance implication
  on arbitrary finite sets. The source-count equality and link restrictions
  are hypotheses; this is not a full Lean formalization of the graph theorem.
  The companion order-64 Lean lemmas check the conditional Ramsey minimum
  degree step used again here.

## Replay

Run `sha256sum -c SHA256SUMS` to verify these source files. The primary small
link census uses [nauty geng](https://pallini.di.uniroma1.it/) and Python 3.
`python3 certify_mixed.py /path/to/geng | diff -u MIXED.log -`
replays all graphs (triangle-free, degrees 2–4) and all 1,320 unordered
common-four matchings. See [PROOF.md](PROOF.md) for the separate, credited
Wagner replay. Its pinned original source is not redistributed here.

The independent census constructs every triangle-free maximum-degree-four
graph one vertex at a time. Each new neighborhood is an independent subset
of size at most four whose old vertices currently have degree below four.
Deleting any vertex of a target stays within the generation family, so each
isomorphism type arises by induction. Dense nauty serves only to identify
isomorphic outputs; the generation does not call geng or use its recursion.
An independent bit-mask compatibility checker consumes this catalog.
With `NAUTY` pointing to the nauty source directory and `GENG` pointing to
a built geng binary:

```sh
cc -O3 -std=c11 -I"$NAUTY" augment.c \
  "$NAUTY/nauty.c" "$NAUTY/nautil.c" "$NAUTY/naugraph.c" \
  "$NAUTY/schreier.c" "$NAUTY/naurng.c" -o augment
./augment > augmented.g6
for n in 8 9 10; do "$GENG" -qtd2D4 "$n"; done |
  ./augment canon | LC_ALL=C sort > geng.canon.g6
LC_ALL=C sort augmented.g6 > augment.sorted.g6
cmp geng.canon.g6 augment.sorted.g6
sha256sum geng.canon.g6
python3 verify_augmented.py augmented.g6 | diff -u AUGMENT.log -
lake env lean Charge.lean | diff -u CHARGE.LEAN.log -
```

The sorted catalogs agreed byte-for-byte in the verification run, with
SHA-256 `1edda6220608422ec5129f2f544eb8876f38c8d4a261a77068b6318a365f7dff`
under the audited nauty build. The independent checker tests 2,400 **ordered**
matchings, of which 64 survive, all with the same canonical eight-vertex
link. The two validation programs use different graph6 representatives.
Lean 4.27.0 checks the charge theorem without `sorryAx`.

This is a written and computational proof of a finite band extension, not a
solution of the unrestricted conjecture or an end-to-end formal proof.
