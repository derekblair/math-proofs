# C12-free strong cliques: exact caps through five

| Maximum degree cap | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum strong-clique size | 0 | 1 | 5 | 10 | 20 | 27 |

A strong clique is a set of selected edges H in an ambient simple graph
G, every pair of which shares an endpoint or has an ambient edge between
endpoints. C12-free means that G has no simple cycle of length twelve,
whether or not the cycle is induced.

The cap-five upper bound uses a written reduction and an exact replay,
not an end-to-end Lean proof. Cap four is not a novelty claim:
[Kumar, Mohar and Pragada, Corollary 1.7](https://arxiv.org/html/2607.02698v1)
bounds the unrestricted strong clique number at cap four by
16·2607/1987 < 21. The included finite replay provides a separate check.
Nothing here claims a first proof or solves the open larger-cap range.

## Lower bounds

The cap-four graph is the twofold blowup of C5, the 10-vertex circulant
with steps ±1 and ±4. It has 20 edges, all pairwise strong.
The cap-five graph starts from the 11-vertex circulant with steps
±1, ±2 and ±4. Delete the unordered pairs 02, 09, 13, 46, 57 and 8–10.
It has 27 edges, degree four at 0 and degree five everywhere else.
A direct replay verifies all 351 strong edge pairs. Leaving all 33
edges gives a cap-six witness, **not** an upper bound at cap six.
All three graphs have fewer than twelve vertices.

Caps zero and one are immediate. At cap two the line-graph
radius-two ball of a selected edge has size at most five, attained
by C5. For cap three, [Andersen's ten-color theorem](https://doi.org/10.1016/0012-365X%2892%2990678-9)
bounds the strong clique size by ten. A 7-vertex cap-three graph
with ten pairwise strong edges is already
[verified in Lean](https://github.com/derekblair/math-proofs/blob/1512f9b6e0eb9d1e4a05ca6fd7fb15f5b305a5fa/research/dossiers/c8-strong-clique/C8SmallDegreeWitnesses.lean).

## Upper bound at cap five

Let k be the maximum matching size in H. The Tutte–Berge theorem
supplies a vertex set U for which k = |U| + Σj, where each component
of H−U contributes j = floor(its order / 2). At most 5|U| edges
touch U. A component contributes at most the smaller of j(2j+1)
and 5j+2, by its order and degree sum. If k≤5, components of index
one and two contribute at most 5j; only one component can have
index at least three. Thus there are at most 5k+2≤27 edges.

An ambient support of k matched edges contains a paired scaffold:
take the k edges and choose one ambient edge between every pair of
matched edges. Enumerate scaffolds by adding each pair with all four
bridge possibilities to every earlier pair. Enumerate all remaining
support edges, always rejecting excess degree and a new edge whose
endpoints already admit an eleven-edge simple path. Remove duplicate
charts only after checking exact isomorphism preserving the k pairs.
A color signature only chooses which representatives to compare.
The scaffold counts through size seven are 1, 1, 4, 19, 360,
2,699, 0. Thus only size six remains, with 62,410 ambient completions.

An inside selected edge must be strong to every matched edge. Count
all inside edges that pass this test as an upper bound. For an exterior
selected spoke rooted at a support vertex x, the outside endpoint must
contact x and meet every matched pair not already met by x. A contact
mask must fit ambient degree slots and cannot contain both endpoints
of an eleven-vertex (ten-edge) support path, or the outside vertex
closes C12. For root feasibility, it suffices to enumerate only
minimal witnesses: one port for each unmet pair, in addition to x.
For two roots in the same pair, replace both roots in their matched
edge by spokes if they have distinct outside neighbors, augmenting
the matching. Hence all exterior spokes at this pair use one root,
or one common neighbor and two roots. The calculation uses the
larger eligible root room or a compatible two-port contribution
of two. The sum of this stock upper bound and the eligible inside
count is at most 27 on every support. No exterior full projection
is required at cap five.

## Replay

```sh
node replay.js 4
node replay.js 5
python3 witnesses.py
sha256sum -c SHA256SUMS
```

Expected results are included. The cap-four independent replay examines
14,234 size-five and two size-six supports and closes the eleven
nontrivial stock cases using exact inside cliques and contact bounds.
For k≤4 at cap four, Tutte–Berge gives at most 4k+4≤20: only
components of index at least two can add surplus and each adds at
most two. The published unrestricted bound already suffices.

## Next substantial target

The underlying target is the repaired C12 case of
[Cames van Batenburg–Kang–Pirot Conjecture 7](https://arxiv.org/html/1903.06087#S1),
not just the small-cap census. The original boundary cap ten is
already covered by the separate
[Lean counterexample family](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean#L370).
The natural large-cap candidate is 11Δ−55, attained by K11 with
private leaves bringing all core degrees to Δ, for Δ≥11.

[Cho–Choi–Kim–Park, Lemma 4.3](https://arxiv.org/html/2003.10139#S4)
implies k≤11. For Δ≥55 and k≤10, Tutte–Berge immediately gives
at most kΔ≤10Δ≤11Δ−55: each component of index j≤10 has
order at most 2j+1 and at most (2j+1)j≤Δj edges.
Thus only k=11 needs a structural argument for this range.

A sufficient structural target is that one can choose a paired
scaffold consisting of K11 with eleven designated spokes. In that
case, every noncore vertex meets at most one designated pair:
between two contacts in distinct pairs, a core path of length 10,
9 or 8 depending on zero, one or two contacted leaves, and the
required spokes, would close a C12 through that noncore vertex.
If the vertex is itself a designated leaf, a contact to a second
pair also closes a C12: a direct leaf-to-other-core edge plus
its own spoke and a length-ten core path suffice, and a direct
leaf-to-leaf edge plus their spokes and a length-nine core path
also suffice. Therefore a selected edge avoiding the core cannot
meet all eleven matched edges. Summing the core degrees and
subtracting 55 gives the target. The required rigidity has
**not** been established.
