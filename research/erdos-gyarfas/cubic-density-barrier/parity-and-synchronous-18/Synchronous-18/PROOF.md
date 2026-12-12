# Exact synchronous layer limit at eighteen sites

With eighteen sites on each of several consecutive layers and a
simple bipartite 2-regular graph between each successive layer pair
(and no other edges), avoiding auxiliary C4 and C8 allows four
layers, but not five. A literal four-layer witness is included.

This is the strict synchronous model with frontier width 36.
It excludes periodic repetition in this model, not arbitrary
asynchronous histories of width 36, and it concerns only auxiliary
C4/C8. In the high/cubic doubling model those lift to C8/C16.
No Lean, priority, or general Erdős–Gyárfás claim.

## Exact reduction and independent search

In the first three layers project each outer site to an edge
joining its middle neighbors. Duplicate pairs would give C4, and
any projected C4 would give C8 after reinserting the distinct
outer owners. Conversely every C4/C8 on three layers projects to
one of these obstructions. Thus the union X of the two projections
is simple 4-regular C4-free; each side is a spanning 2-factor.
The 64 unlabelled isotypes are the exact graph6 output of nauty
geng -q -f -d4 -D4 18. Cover all three-layer graphs by using each
listed isotype and enumerating its ordered 2-factor decompositions.
Outer labels are chosen lexicographically by the projected edge,
which loses no continuation because we enumerate every candidate
2-factor on the actual current layer.

For any append, the next interface gives a new spanning 2-factor
F on the current last layer. A pair cannot be repeated (C4).
A simple old path of length 2 or 6 between its endpoints would
close C4 or C8 through the new site, so that pair is forbidden.

The independent C++ checker walks the actual old paths for these
unary bans. It then enumerates every spanning 2-factor from the
surviving pairs, rejecting duplicates and projected C4 in the
last three layers already during insertion. It checks every
unrejected full candidate by literal new-root DFS for C4/C8,
including cycles touching more than three layers. It repeats this
at layer five for every survivor, so no extrapolation is needed.

The separate Python checker uses the following exhaustive cycle
classification to prune earlier. In any new C8, suppress each
of its k new-layer vertices to its new projection edge (2 original
steps); k lies between 1 and 4. All old portions between projected
edges have even length because their endpoints are in one layer.
- k=1: one old simple length-six path, already banned.
- k=2: if the new projection edges meet at x, the other endpoints
  need an old simple length-four path avoiding x. If the two
  projection edges are disjoint, the remaining old paths must each
  have length two, connecting complementary pairs of endpoints.
  Their old middle vertices are necessarily different: a common
  middle vertex would have four neighbors in the last layer,
  but every penultimate-layer vertex has exactly two there.
- k=3: the three new projection edges form a simple three-edge
  path. Its endpoints have an old two-edge path.
- k=4: the new factor itself has C4.

Conversely each condition gives a literal simple C8 by expanding
through distinct new owners. Thus the incremental exclusions
are complete and sound. The Python checker additionally tests
every accepted graph by literal full adjacency DFS. Its shuffled
search was run in two segments (catalogue order seed 315887).
The two implementations agree on accepted layouts for every
individual isotype, not merely on the total.

The C++ census produced 146,406 ordered initial 2-factorizations,
432 fourth-layer candidates surviving its projection sieve,
148 valid four-layer layouts (not an isomorphism count), and no
valid fifth-layer layout. verify.py also independently rebuilds
the full four-layer witness and checks all ordinary C4/C8s with
an exhaustive DFS at every possible minimum vertex.

## Replay

Run bash replay.sh with Python 3 and a C++20 compiler supporting
unsigned __int128. The C++ audit regenerates all counts; verify.py
cross-checks the two preexisting independent census receipts and
the literal witness. Set GENG=/path/to/geng to exactly regenerate
and compare the first projection isotype catalog. Set
FULL_PYTHON=1 to regenerate both Python receipts as well (minutes,
depends on machine). The archive contains source and small
receipts only.
