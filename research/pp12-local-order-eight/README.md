# Order-12 elation quotient: no order-eight symmetry of a derived K12 factorization

No 1-factorization derived at any root row in an order-12 elation
semibiplane admits a vertex automorphism of order 8. This excludes the
unsigned quotient before any lift. It does not require an action on
the rooted partitions, much less on the entire quotient or a plane.
Together with previous exclusions of local automorphisms of orders
3,5,7,11, the local factorization group must be a 2-group of exponent
dividing 4 (an order larger than 8 is impossible for a 2-power
permutation on twelve vertices). Arbitrary involutory planes and the
order-12 existence question are not resolved.

## Involution-cycle cross-check (known)

Let a vertex involution of a K12 1-factorization have k transpositions and
f=12−2k fixed vertices. If f>0, the invariant matchings pair fixed
vertices among themselves, and every edge between fixed vertices
belongs to an invariant matching. Hence there are f−1 invariant
matching colours. Each invariant matching must cover the moved
vertices internally, with no repeat of any edge between colours.
Thus f−1≤2k−1 and k≥3. If k=3, then in each invariant matching an odd
number of the moved vertex pairs must use their transposition edge:
all other such pairs are matched two at a time, equivariantly.
There are five invariant matchings but only three transposition
edges, which cannot repeat. Thus an involution has k=4,5 or 6.
This conclusion already occurs in
[Seah–Stinson, Table 2 and Lemmas 4.2–4.3](https://doi.org/10.1090/S0025-5718-1988-0929557-1);
our short argument is an independent check only.
For k=4 the three invariant colours use transposition-edge counts
(4,0,0) or (2,2,0), up to permutation, because every transposition
edge occurs in one and each count is even. No exclusion of that
whole involution type is claimed.

## Complete order-eight census

An order-8 vertex permutation on twelve vertices has exactly one
8-cycle. The remaining four vertices give cycle types (4), (2,2),
(2,1,1), or (1,1,1,1). Choose the canonical consecutive-vertex
representative of each. This exhausts all order-8 subgroups for
coverage: any particular generator is conjugate to one of the four.
No factorization-isomorphism quotient is needed.

Each invariant factorization is a disjoint union of whole orbits of
perfect matchings under the chosen permutation. In one eligible
orbit, the matchings must be pairwise edge-disjoint. Their union
is a disjoint union of edge orbits, and selecting matching orbits
that exactly cover the edge orbits is necessary and sufficient.
Enumerate every perfect matching by pairing the least unmatched
vertex with every possible mate (10,395 total). Retain one entry
per eligible matching orbit; then exhaust exact covers by choosing
one orbit through a fixed uncovered edge orbit. The Python
independent generator instead covers the individual 66 edges,
using distinct edge coordinates and a fixed lowest-edge heuristic.

| Vertex cycle type | Edge orbits | Eligible matching orbits | All labeled completions |
|---|---:|---:|---:|
| 8+4 | 10 | 21 | 0 |
| 8+2+2 | 12 | 35 | 0 |
| 8+2+1+1 | 12 | 133 | 192 |
| 8+1+1+1+1 | 14 | 291 | 0 |

Both generators produce the exact same ordered 192 labelings.
The prior [Seah–Stinson Table 3](https://doi.org/10.1090/S0025-5718-1988-0929557-1)
also reports 133 eligible orbit entries and 12 normalizer classes for
the only nonempty cycle type.

## Rooted geometry and incompatibility

For the quotient block model see
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
Its 12×12 array of 6×6 permutation blocks defines row and column classes.
Distinct rows or columns in different classes have exactly two common
incidences; same-class distinct pairs have zero. Fix a root row; the
12 columns incident to it are the vertices, one per class. Every outside
row meets exactly two of those columns, and every pair of those columns
meets a unique outside row. Thus the outside rows are the edges of K12,
and each of the other eleven row classes is a perfect matching (one
incident row per vertex), which defines an edge colour.

The five other rows of the root class are anchors. Every nonroot
column of class j meets one anchor, plus outside rows forming an edge
set in K12−j. Its intersections with the other root columns force
degree two at every remaining vertex, and it uses every edge colour
once by the permutation block condition. Across the five nonroot
columns in class j the 2-factors partition K12−j. In distinct classes,
two nonroot columns share two rows. Exactly one of these is an
anchor if their anchors agree, otherwise neither is. Therefore
the intersection matrix of two deleted-class partitions has rows
and columns permutations of (1,2,2,2,2). Enforcing that matrix
condition but not equality of anchor identifications across
multiple classes is a safe relaxation.

The exact rooted scan only uses three distinct deleted vertices
0,1,2 in the 8-cycle. A candidate rainbow factor is found by choosing
one edge per colour and keeping degrees at most 2 on these eleven
vertices; the total number of edges forces all degrees to be 2.
A partition is an exact cover by those factors. Scans compare all
ordered pairs of partitions in consecutive deleted classes.
The producer translates complete domains using the order-eight
permutation but does not correlate which elements are chosen.
The independent C++ verifier directly regenerates each domain,
using distinct edge indexing and branch ordering. Across all
192 labelings, the 0-deleted domains contain 94,256 rainbow factors
and 32,640 partitions, with 5,879,264 ordered 0→1 candidate pairs
and 32 compatible links. None can be concatenated to a legal
0→1→2 path, before any 0→2 condition or common-anchor test.
Thus no allowed labeling can underlie a quotient.

Run `./replay.sh` with Lean and a C++17 compiler; use a workspace
TMPDIR. It verifies frozen source hashes, both complete census logs,
exact equality of the census digests, both rooted scan tables,
and the Lean output. Lean checks the finite cycle arithmetic,
not the exhaustive factorization/partition searches or incidence-model
translation. No proof axioms beyond standard Lean propext and Quot.sound
are used by the arithmetic lemmas.
