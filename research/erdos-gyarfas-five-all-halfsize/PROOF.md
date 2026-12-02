# Universal exact-four residual in the generic half-size pole comparison

Let (G) be a smallest finite simple counterexample to the
Erdős–Gyárfás conjecture, of order (N). Let (H) be a connected
finite simple dyadic-free two-pole, of order (h) with (2h≤N),
with both terminal degrees exactly two and all other degrees at
least three. No literal containment of (H) in (G) is needed.
Consider the possible case of exactly four distinct lengths (S)
of simple terminal paths in (H).

## Previously sealed reductions

The generic four-length minimum, exact-four structural restrictions,
AP exclusion, short-spine exclusion, and distance-three theorem are
prerequisites. In particular (H) is biconnected, its terminals
have distance ≥3, (H) remains connected on deleting the terminals,
(S) is not an arithmetic progression, the longest terminal
length (L) is ≥26, and (H) has at most one outside component with
exactly two contacts on any fixed longest terminal route. Such a
component realizes every deficit as an alternate route between
its two contacts. See the retained proof documents and archive
digests in the midpoint-budget packet.

Write (D=\{4,8,16,\dots\}). The old fresh smaller repairs force
(S\cap D\ne\varnothing), ((S+1)\cap D\ne\varnothing), and
((2S+1)\cap D\ne\varnothing), where (2S) is the actual two-fold
Minkowski sum. The sum hit forces both parities. It is not
necessary to impose (2S+0,+2), since those even-offset hits
follow by using the same terminal length in the two copies.
No midpoint-doubling hypothesis is used.

The earlier midpoint-budget certificate enumerates every profile
satisfying these conditions and additionally ((S+2)\cap D\ne
\varnothing). Its *graph order* assumption (2h+1<N) forced this
arithmetic hypothesis but was not otherwise used in its exact
cover proof. Therefore those 402 support profiles are excluded
even at the bare half-size boundary whenever (S+2) happens
to hit (D). The current companion replay considers precisely
the complementary case in which (S+2) misses (D).

## Independent exact residual

The general four-spectrum bound remains (L+1≤6[2(e+1)+4(e+2)]),
using two open-gap stabs because the spectrum is not an AP, and
(e≤2) even positive deficits. Thus (L≤131). The generator
uses 132 as an innocuous inclusive envelope, enforcing the sharper
parity-dependent bound explicitly. The domain of a possible spectrum
must contain one term in (D) and a distinct term in (D-1).
Enumerating those two terms and independently the remaining two
terms is complete. Sort, deduplicate, and apply parity, length,
progression, (2S+1), and missing (S+2) constraints.
This gives 37,257 raw profiles, all enumerated independently of
the prior master profile file.

Use the previous local capacity bound and relaxed gap-support test
unchanged, retaining 4,461 and 3,662 profiles respectively.
The latter contains 3,260 one-gap and 402 two-gap domains; its
maximum candidate longest length is 75.
The latter result was cross-checked byte-for-byte against the
difference of the independent earlier generic support file and
the 402-profile midpoint chamber, but neither is needed to
regenerate the residual. All replay claims concern actual exact
profile outputs. A cover survivor, if present, is not a graph
witness because a pruned representative need not realize every
length or preserve degree away from the spine.

## Two final contact-capacity filters (no exact search required)

A fixed deficit d already has at most p open-gap stab classes,
or one if 2d misses the positive deficit set. Within a class
of chords the common span is d+1. The difference f between
the first and any later start is therefore at most L−d−1
as well as d. Retaining only the old admissible separations
in this truncated range upper-bounds their count.

For a power-ear class with deficit d, let w be the smallest
possible span (d plus the least power length at least two
whose single-ear cycle is nondyadic and fits the route).
Every interval in the class has span ≥w. Its later start c
is at most L−w, whereas the first right endpoint b is at
least w; hence every allowed positive overlap b−c is at
least 2w−L. The old permissible-overlap list is intersected
with this bound. Any two starts in the class differ by at
least two: a one-unit difference forces overlap at least
d+1, because both ear weights are ≥2 and starts and ends
increase strictly. This would give a forbidden lengthening
crossing route. Thus the group is also bounded by
1+floor((L−w)/2). This is a safe bound on each stab class;
assign any interval meeting two stabs to just one class.

For the largest positive deficit d we can bound the total
number of distinct contacts more directly. Enumerate its
possible representative interval endpoints and weight k
(k=1 for a chord, a power ≥2 for a selected power ear) with
span−k=d and with the local cycle 2·span−d nondyadic.
No two items for this same deficit can be nested: if the
outer item is a power ear they give a cycle of length twice
its power, and an outer chord cannot properly contain an
interval of that deficit, having the minimum span d+1.
Duplicate intervals cannot occur either (duplicate chord
or twice the chosen power). Disjoint or touching intervals
would combine to deficit 2d, impossible as d is largest.
The remaining strictly crossing pairs are only permissible
if their crossing-route deficit is 2d−2·overlap in the
allowed set including zero and their literal cycle of length
2·envelope_span−2d is nondyadic.

Take a maximum, over pairwise permissible interval sets,
of the number of distinct interval endpoints, plus the
number of additional contacts permitted by the ear items.
Each nonchord can give at most two further contacts. If
no allowable four-contact deficit matrix contains d, each
such item can give only one further contact, since its
kept power ear necessarily appears as a pair in the actual
four-contact representative. Union counts never understate
possible contacts: the bound only subtracts known duplicate
interval endpoints and adds the private contact budgets.
The first pass substitutes the safe span cap if this interval list
exceeds 40 candidates. Repeating the same clique maximization at
cap 1000 covers every list (the longest route is ≤75, and there
are at most seven possible shortcut weights with at most 76
placements apiece). Combining this contribution and the bounds
for other deficits, each route vertex must receive at least one
extra incidence. The first pass excludes 2,232 profiles; the full
pass excludes those same ones and 406 more. Exact search is needed
only for the remaining 1,024. Literal path/cycle tests of 5,293
two-item graphs audit the same-deficit compatibility formula.

## Compressed replay implementation

The search is exactly that of the midpoint-budget packet. It uses
the same explicit weighted three-/four-contact tree reconstruction,
two-contact saturated pair filters, power-arm gap admissibility,
portal incidence caps, and exact checks for already-created weighted
dyadic cycles or actual terminal path lengths outside (S).
No positive witness selection or new known terminal paths are
assumed. Every actual (H) supplies this necessary skeleton.

A source optimization replaces Python generator-based recursive
existential loops with the same ordered explicit loops, and caches
candidate viability inside one branching state. At a fixed state
the selected items, interval mask, their graph and its incidences
are unchanged while checking candidates for different uncovered
vertices, because any temporary insertion is restored.
Therefore this memoization does not change candidate order or
even the exact branch-state counts. The older uncached source is
included separately for a replay comparison on a fixed sample.
No cutoff on the size of a weighted path or cycle is added.

The 1,024 remaining profiles are sorted by (L) then lexicographically,
and divided into contiguous deterministic shards of 16 (with a
final shorter shard). Each shard freezes its inputs, and its output
is atomically sealed only after checking that there is exactly one
Boolean/status row per expected profile with the displayed order
and exact IDs. An optional printed surrogate is preserved as part
of its original shard log. A replay may resume from already sealed
local shards or start without any results. A final validator
checks coverage and summarizes witnesses (if any) and exact
state counts without treating partial shards as completed work.

## Result

All 3,662 independently supported residual profiles are excluded:
2,232 by the first span/contact bound, 406 additional by the same
bound with its full compatible-layout search, and the remaining
1,024 by weighted representative search (85,718 states, zero
reduced-cover survivors). No shapes are omitted: replay regenerates
both cap sets and tests their exact disjoint complement partition.
The separate midpoint-spectrum case contributes 402 already excluded
profiles (18,573 states). Thus the whole generic half-size comparison
2h≤N forces at least five actual terminal path lengths, without
a midpoint order restriction, pairing geometry, or a claim to
resolve the full conjecture or to exclude exact five.

The optional native C++ backend mirrors the same depth-first search
for a bad weighted terminal path or the bad path closed by a new
edge. Its marked-vertex set has the same simple-path semantics,
and adjacency updates mirror the Python add/remove operations.
The exact branching, shape generation, incidence, and gap-mask
logic remains Python. The provided comparison asserts identical
state counts and outcomes under both sources for the control sample.
Either backend can independently replay the residual archive;
the default uses Python only.

Midpoint companion archive SHA-256:
d1ea1f029620c05b5e4c3fe91a1927feb107ed621fc0d588b36ccb8a2364fd44.
