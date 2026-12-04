# Five empty squares are impossible in the degree-{5,6} case

A square-free 683-edge Q8 graph whose degrees all lie in {5,6}
needs at least **six** empty squares. The [unconditional bound
here](EMPTY5.md) is five. The extra step is exact computer-assisted
exclusion of the degree-{5,6} branch with z=5. It is not an
unrestricted upper bound or a Lean proof.

In this branch e=0, so five empty squares force exactly four
opposite squares. The witness construction in [EMPTY4.md](EMPTY4.md)
gives each empty square at least two opposite witnesses in distinct
external directions. An oriented opposite square fixes its two
absent edges and its two opposite retained edges. Its *compatible
roots* are the coordinate squares containing one of its two absent
edges and not using its occupied direction.

## Why one connected four-witness roster suffices

Join two actual opposite squares when they have distinct occupied
directions and at least one common compatible root. For any empty
root in a realizing graph its true witnesses belong to one connected
component: witnesses in different occupied directions are adjacent,
and there are at least two occupied directions. A component of size
two can supply at most one empty root. Otherwise two roots share the
same pair, hence share an edge by EMPTY5.md; their repeated external
direction requires three witnesses. A component of size three
supplies at most three empty roots: four would make some pair of
witnesses repeat, forcing both of those roots to have all three
witnesses and any other root in the component to contain their
common missing edge. That edge can lie on at most two of the empty
roots, since each endpoint misses at most three directions. Singleton
components cannot supply a root. Thus five empty squares require
all four opposites to lie in a single connected component.

Every oriented opposite square of Q8 can be mapped to the oriented
opposite on axes 0,1 at the origin by a cube isometry. We normalize
one arbitrary actual opposite to this standard case. The code
also reruns with a different normalization, passing identically.

## Necessary-condition search

Enumerate every connected four-opposite set containing the fixed
opposite by recursively appending a neighboring opposite. Discard
incompatible fixed edge bits or any degree-budget violation: no
vertex can have more than three missing edges. This prune is
monotone as the set grows. Memoization uses sorted 12-bit IDs per
level; there are 3,584 oriented opposite possibilities.

On each completed set enumerate five distinct empty root squares,
each with at least two compatible witnesses in different directions
and all four edges fixed missing. If a direction outside the
root is not occupied by any compatible witness, at least one of
the four attachments in that direction must be missing. Otherwise
the full-attachment argument would force a fifth opposite square
or one present in the four-list but incompatible with this root.
Try every missing-edge choice for each unsatisfied requirement,
excluding edges forced present and choices exceeding the
three-missing-edges budget at an endpoint. Use an unmet requirement
with the fewest legal edges. This is exact for these necessary
conditions, not for arbitrary graph realizability. No local package
satisfies even this weaker model, which suffices for exclusion.

Replay, standard C++20:

    g++ -O3 -std=c++20 five_empty_local.cpp -o five_empty_local
    ./five_empty_local
    ./five_empty_local 1777

Each run enumerates 44,988 feasible connected opposite triples,
11,205,876 feasible connected quadruples, and completes 5,833,560
five-root choices before the attachment test. No satisfying
necessary core. Both exact output logs agree byte for byte.
