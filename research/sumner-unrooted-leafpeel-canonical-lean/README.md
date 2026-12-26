# Exact unrooted and global-reversal canonical keys

An actual finite oriented tree is a Mathlib simple tree with a
relation orienting each undirected edge in exactly one direction.
A rooted key obtained by taking any signed grammar realization,
normalizing it, and packing its bit word is independent of the
chosen presentation. Two rooted keys are equal precisely when a
concrete directed isomorphism maps their specified roots.

`canonicalKey_iff_iso_reverse` minimizes over all vertices and
both signs. Equality holds exactly for directed isomorphism or
directed isomorphism after reversing every edge on one side.
`selectedKey_iff_iso_reverse` proves the same classification
for any nonempty root selector invariant under the underlying
graph isomorphism. `centerKey_iff_iso_reverse` applies it to
minimum-eccentricity graph centers. Equality classes agree with
the all-root key, not necessarily the numeric key values.

The graph-theoretic synchronous leaf selector is additionally
formalized in `LeafPeelKey.lean`: remove all current degree-zero
or degree-one vertices in one round until at most two remain.
For actual finite trees, sufficient fuel yields a nonempty set
of at most two vertices. Every active induced graph remains
preconnected and peeling strictly decreases its order whenever
a round is permitted. The survivor set is preserved by graph
isomorphism, and `peeledKey_iff_iso_reverse` verifies the exact
classification for the resulting minimum over both signs.
There is no assertion that the center-selector numerals, the
all-root numerals, and the peel-selector numerals are the same.

This does not assert agreement with a particular optimized
queue implementation or enumeration or prove its numerical census or tournament covers.

The files under inputs/ are unchanged preceding Lean proof
sources. Use Lean 4.27.0 with Mathlib in LEAN_PATH; run
`sh replay.sh` with optional LEAN executable override.
