# Arbitrary four-mark divergence with one tree edge fixed

This strengthens the sibling [four-circuit theorem](../prescribed-cdc-four-circuit/README.md).
Let T be a trivalent tree with its leaves labeled by four nonempty
marked sets. Assume that after identifying same-mark leaves, every
cut separating a nonempty proper subset of the four marks has size
at least four. On each mark prescribe an arbitrary F₂² divergence,
provided their four values sum to zero. On any one chosen physical
tree edge prescribe any of the three nonzero F₂² values. Then there
is an assignment of nonzero F₂² values on all edges, with the
specified edge value, the prescribed divergences at the four marks,
and zero divergence at every other vertex.

This is a relative group-connectivity assertion on the four marked
vertices. It does not prescribe demands at internal tree vertices,
handle two simultaneously prescribed edge values, certify five
marks, or imply their unrestricted cycle double cover problem.

## Exact verification

Cut the chosen edge at its midpoint and normalize both stems to 1 by
one palette automorphism. Let A and B be the two first-three flux
sets from the [certified table](../prescribed-cdc-four-circuit/README.md).
Each half's fourth flux is determined by its first three and the stem.
Combining the halves realizes precisely the XOR sumset A+B at the
first three marks. The four combined values automatically sum to
zero because the two identical stem values cancel. Hence it suffices
to check that A+B is all 64 profiles for each robust pair.

The standalone boundary checker expands every labeled relative
pairing in the same previously verified exact table. It checks all
30,017,511 robust pairings; 29,841,088 have |A|+|B|>64, immediately
forcing a full sumset, and the other 176,423 are checked by exact XOR
sets. A previously full state can be combined with any nonempty
peer and is automatically full. No coordinatewise-maxima
approximation is used for these fixed-edge claims.

The result depends on the previous exact certificate and written
graph reduction. It is not end-to-end Lean, not a priority claim,
and gives no fixed-edge assertion outside the stated model.

## Replay

From this directory:

    sha256sum -c SHA256SUMS
    d=$(mktemp -d)
    cat ../prescribed-cdc-four-circuit/states-* > "$d/states.txt"
    c++ -std=c++20 -O3 audit_boundary.cpp -o "$d/audit_boundary"
    "$d/audit_boundary" "$d/states.txt" | diff -u BOUNDARY-AUDIT.log -
