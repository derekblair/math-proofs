# Four fixed vertices: census and connected nonbipartite invariant-pack subclass

This packet is about a local involution of the vertex automorphism
group of a derived K12 one-factorization of an order-12 elation
semibiplane. It gives the complete census for vertex type 2^4 1^4
and rules out one complete invariant-pack subclass. The subclass has
three invariant matchings using (0,2,2) transposition edges, in some
order, with connected nonbipartite union on the eight moved vertices.
The other five subclasses remain unscanned except for a timing
sample; no order-12 existence or global symmetry conclusion follows.

## Exactly six invariant packs

The four fixed vertices must be paired internally in each invariant
matching. Every edge between them has its colour fixed by the
involution, so there are precisely three invariant matchings, using
one of the three distinct perfect matchings of that K4 in each.
The four transposition edges must also belong to the invariant
pack, since they are fixed as unordered pairs. Moved pairs are
either internally matched, or paired two at a time with one of
two equivariant alignments. Thus each invariant matching uses 0,2
or4 transposition edges, and the ordered count list is (0,0,4)
or (0,2,2) after sorting. The invariant pack therefore covers all
ten fixed edges and precisely four of the 28 free edge orbits.

The type-preserving marked normalizer on graph labels independently
permutes the four fixed vertices and the four moved pairs and
flips moved pairs arbitrarily. Dividing by the common all-pair
flip gives |N(G)/G|=4!·4!·2³=4,608. The primary and independent
models use opposite choices of which pair flip to normalize.
No such action is assumed to act on chosen partitions or to
extend to a quotient automorphism.

The literal perfect-matching enumeration gives 75 invariant
matching choices and 1,728 eligible nonfixed matching orbits (an
orbit is eligible iff its matchings are edge-disjoint). The
independent generation constructs invariant matchings by picking
one of three fixed-side matchings and one of 25 equivariant
perfect matchings on the moved eight vertices. The valid disjoint
invariant triples covering all ten fixed edges are exactly 972.
Their disjoint normalizer orbits are the six rows below; both
exact models verify full coverage.

| Pack | Counts of transposition edges | Moving-side components | Bipartite | Pack orbit size | Pack stabilizer |
|---:|---|---|---|---:|---:|
| 0 | (0,0,4) | 4+4 | No | 36 | 128 |
| 1 | (0,0,4) | 8 | Yes | 144 | 32 |
| 2 | (0,0,4) | 8 | No | 144 | 32 |
| 3 | (0,2,2) | 4+4 | No | 72 | 64 |
| 4 | (0,2,2) | 8 | Yes | 288 | 16 |
| 5 | (0,2,2) | 8 | No | 288 | 16 |

The final row is exactly the requested geometric subclass.
The component and bipartiteness properties are stable under
normalizing relabeling, and independently checked by simple
graph traversal and finite Lean checks for the six pinned packs.

## Complete invariant factorization census by pack

A full invariant one-factorization consists of its invariant pack
plus four eligible nonfixed matching orbits covering the remaining
24 free edge orbits. Every nonfixed matching avoids every fixed edge,
so for any chosen fixed vertex its neighbour lies in a moved pair.
A two-element matching orbit covers both edges from that fixed
vertex to the moved pair containing its neighbour. Hence the
four moved pairs partition the starters into four role lists, and
a full cover uses exactly one starter from each list. Every pack
has exactly 768 eligible starter orbits avoiding its covered edges.

List each pair of disjoint starters for two roles and index by union
edge support; iterate disjoint pairs for the two remaining roles
and find complements. Repeated supports retain their multiplicity.
This accounts for all labelled covers. The primary model works
in edge-orbit coordinates, normalizing full covers under their pack
stabilizer. Every full cover normalizes to one of these cases
since its invariant matching pack is intrinsic to the marked
action. Two completions of the same representative pack are
equivalent exactly when related by its pack stabilizer.

The independent physical implementation uses different edge
coordinates, a different fixed vertex, and a different role split,
and independently recounts every labelled cover conditional on each
pack. For each nonidentity element of the pack stabilizer it lists
all fixed covers: such covers must consist of whole cycles of that
element on starter IDs, filtered by edge-disjointness, and tested
for exact cover in physical coordinates. Distinct fixed occurrences
are deduplicated by injective four-digit packing. Thus the
nonfree union is counted independently, then each supplied free
representative is proved valid, free, and disjoint in orbit from
the others. Its orbit size is the full pack stabilizer order,
and the sum of these sizes exhausts the independently counted
free-labelled covers. This independently certifies full coverage.

| Pack | Labelled conditional covers | Marked normalizer orbits | Free marked orbits |
|---:|---:|---:|---:|
| 0 | 172032 | 1975 | 978 |
| 1 | 170496 | 5928 | 4872 |
| 2 | 170496 | 5394 | 5268 |
| 3 | 172032 | 3638 | 2116 |
| 4 | 170496 | 11088 | 10224 |
| 5 | 170496 | 10728 | 10584 |
| Normalizer totals | — | 38751 | 34042 |

Conditioned labelled totals must be weighted by the pack orbit sizes.
This gives 165,888,000 labelled covers in all, 156,865,536 free.
The 38,751 marked quotient count agrees with case 73 of
[Seah–Stinson, Table 3](https://doi.org/10.1090/S0025-5718-1988-0929557-1),
but completeness of our census does not use that result.
These are marked classes (a factorization with multiple distinct
marked involutions may be represented more than once).

The earlier local exclusion series forces each derived root K12
factorization's vertex automorphism group to have order at most 2.
Since a marked involution already has order 2, any nontrivial
stabilizer of its factorization in the marked normalizer quotient
would give a relabeling outside the marked group and violate that
bound. Therefore it is safe to discard all nonfree labelled orbits
before testing rooted domain compatibility. This reasoning uses
no assumption of invariant partition choices.

## Exact necessary unsigned test on pack 5

For the block model see [Moorhouse, Planes, Semibiplanes and Related
Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
The twelve root columns incident to a fixed root row are graph
vertices, one per column class, and the other-class rows identify
with their pairs of root columns. Each other row class defines a
perfect matching, an edge colour. Each nonroot column of class j
has one anchor in the root's row class, together with a 2-factor
on K12−j (degree two because each other root column meets it in
two rows). Permutation blocks force one edge of every colour and
the five nonroot columns partition K12−j into such rainbow factors.
Two nonroot columns of distinct classes have exactly two common
rows; one is a common anchor if and only if their anchors agree.
Thus the 5×5 overlap table between deleted-class partitions has
every row and column a permutation of (1,2,2,2,2). This is necessary
even when one relaxes consistency of anchor names around cycles.

Each rainbow domain is generated by choosing one edge per colour
with all degrees at most two: eleven edges on eleven vertices
force equality. Choose a not-yet-covered edge and a factor
covering it at each step to exhaust all partitions. Compute
domains for moving vertices 4,6,8,10, but stop immediately if an
empty domain is found (a certified rejection; uncomputed sizes
are logged as −1). Otherwise their involution partners have
equal domain cardinalities, so choosing both first roots in the
smallest-domain pair minimizes the first Cartesian product among
moving vertices, ties in increasing coordinate order. The third
root is the representative of the second-smallest moving pair;
a surviving triangle may be tested against its fourth partner.
The four fixed vertices are not searched by this circuit. One
solver translates full partner domains while the independently
coded solver generates all needed partner domains directly,
with different edge coordinates and different branch orders.
No chosen partitions are identified under the marked involution.

The exact indexed range for this class is [23458,34042). Only this
range receives a complete rooted search; any other pack counts are
census or pilot, not claims of incompatibility.

| Free roster interval | Cases | Minimized first pairs | Links | Two-step paths |
|---|---:|---:|---:|---:|
| 23458–26103 | 2646 | 21299060 | 256 | 0 |
| 26104–28749 | 2646 | 19958494 | 211 | 0 |
| 28750–31395 | 2646 | 21111194 | 220 | 0 |
| 31396–34041 | 2646 | 19115805 | 196 | 0 |
| Total | 10584 | 81484553 | 883 | 0 |

The directly regenerated independent row database agrees on all
10,584 cases. The largest observed domain has 685 partitions,
and 121 instances already have a certified empty domain.
The fixed first pair of vertices 4,5 would test 186,949,427
pairs (counting a potential product even on an instance rejected
at another vertex); the chosen pair tests 81,484,553. None of
its 883 first links extends to any two-step path. The other 144
marked pack-5 candidates are already ruled out by nonfree
stabilizers, so the entire geometric subclass is excluded.

Run `./replay.sh` with Python 3, a C++17 compiler, and Lean 4.
Use an isolated workspace TMPDIR. Replay recomputes the entire
six-pack census, then both complete compatibility tests for
pack 5 with a two-worker maximum and explicit indexed range
audits. Lean verifies the finite geometry signatures and small
arithmetic; the incidence argument and exhaustive censuses are
not formalized in Lean.
