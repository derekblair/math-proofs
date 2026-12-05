# Two-fixed-vertex local involution in order-12 elation quotients

This is a scoped proof about the vertex automorphism group of a
derived K12 one-factorization in an unsigned order-12 elation
semibiplane. It excludes any local involution of vertex cycle type
2^5 1^2. It does not check involutions of types 2^4 1^4 or 2^6,
global collineation actions, or the existence of an order-12 plane.

## Perfect matching orbits and marked normalizer restriction

The two fixed vertices must pair with one another in every invariant
perfect matching. There is at least one invariant matching, since
the edge between those fixed vertices lies in a unique colour and
is fixed. Hence there is exactly one. Each of the five transposition
edges must also belong to that invariant matching, for the same
unique-colour reason. Thus its six edges are completely forced.
The 60 other edges form 30 free edge orbits. All remaining ten
matchings split into five two-element orbits; such an orbit is
eligible iff its two matchings use disjoint edges, necessarily
avoiding all six fixed edges.

Enumerating every perfect matching by pairing the least available
vertex with every compatible mate gives exactly 2,480 such eligible
orbits. The primary producer avoids fixed edges from the start,
while the alternate producer first enumerates 10,395 complete
perfect matchings and filters. There are 81 invariant matchings
in that undeclared-edge enumeration, of which only the particular
forced one can occur in a complete factorization. This is consistent
with [Seah–Stinson, Table 3, case 72](https://doi.org/10.1090/S0025-5718-1988-0929557-1),
which reports 2,561 eligible matching-orbit entries before using
the forced matching, and 5,676 normalizer classes. Completeness
of these replays does not need their result.

The marked vertex involution G swaps consecutive pairs of
moving vertices 0 through 9 and fixes vertices 10 and 11.
A normalizer map permutes the five moving pairs, can flip
each pair independently, and can also interchange the two
fixed vertices. Since |G|=2, every normalizing map commutes
with its marked generator. Modulo G there are 5!·2^5·2/2 = 3,840
maps, exactly represented by a zero flip at the first pair
(the primary model) or the even choices of total pair-flip
parity (the independent model). Globally flipping all five
pairs interchanges the parity classes. Both generators
independently verify there is only one identity induced
permutation on the eligible matching-orbit IDs. As these
are group actions, the induced actions are faithful.

Preceding results bound every derived local factorization's
vertex automorphism group by two. Thus if the marked involution
occurs in a candidate root factorization, its full group equals
G and its stabilizer in N(G)/G is trivial. This permits exact
discard of all nonfree marked classes. It does not prescribe
how the symmetry acts on any selected partition.

## Independent exact census and free coverage

An invariant one-factorization is exactly the forced matching
plus five eligible matching orbits covering the remaining
edges. The primary search uses supports in 30 graph edge
orbits. If a sorted list S is lexicographically canonical
under N(G)/G and its least ID is l, each s in S has orbit
minimum at least l; otherwise an image with smaller first
ID contradicts canonicality. In particular l is itself
least in its ID orbit. Start exact cover with each such
least lead, requiring subsequent IDs and their orbit minima
not to fall below it. Exclude the current lead from repeat
choice. Recursing on a not-yet-covered edge orbit still
allows every possible completion. At each leaf all images
with potentially smaller or equal sorted lists contain l,
since no image can contain a smaller ID. Comparing only
these images suffices both for canonicality and stabilizer
size. The map lists to compare are disjoint across the
lead's candidate inverse images in S, because permuting
the IDs is bijective.

The exact result is 5,676 canonical marked classes, 5,669
free and seven of stabilizer order 5. The primary visited
84,672 full covers under its leading-ID condition.

The independent physical census uses different edge
coordinates and independently enumerates eligible orbits.
Each pair of matchings has one partner among the five moving
vertex pairs for fixed vertex 10, and the orbit covers both
physical edges between that fixed vertex and the partner
pair. Each of the five partner roles therefore occurs
exactly once in a full cover. This partitions eligible
orbits into five candidate lists. Meet in the middle:
count disjoint pairs in lists 0/1 by their union mask,
and count completions from every disjoint triple in
lists 2/3/4 whose complement is one of those masks.
Repeated masks retain multiplicity. This gives the exact
21,774,336 labeled cover total independently.

For each nonidentity normalizer map, a fixed cover must be
a union of entire cycles of eligible matching-orbit IDs.
Only cycles with disjoint supports can be used. The physical
replay enumerates exact covers of the 60 free edges from
these cycle supports, and deduplicates across maps by
injective sorted 12-bit ID coding (five digits, each positive).
It finds 21,504 fixed incidences and 5,376 distinct nonfree
labeled covers, for 21,768,960 free covers. The same program
checks the supplied free representatives are actual covers
with pairwise-disjoint 3,840-element normalizer orbits whose
total size is 21,768,960. That proves exact free coverage
without relying on the primary canonical filter.

## Rooted unsigned test

Use the unsigned elation semibiplane model in
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
The root row has one root column in each class; these twelve
columns are the vertices of K12. Every row outside the
root's class is uniquely indexed by which two root columns
it meets. Each outside row class is a perfect matching
because each root column meets it once. Thus these classes
define the eleven edge colours.

Each nonroot column of class j meets one row of the root
class (an anchor), and a spanning 2-factor on K12−j (by
meeting each other root column in two rows). It uses one
edge of each colour by the permutation blocks. The five
nonroot columns at j partition K12−j into rainbow
2-factors. Two nonroot columns in different classes
meet in two rows, one a common anchor iff anchors agree.
The resulting 5×5 overlap table between any two
partitions must have every row and every column be a
permutation of (1,2,2,2,2). The test does not need to enforce
agreement of anchor bijections around cycles.

A rainbow factor is enumerated by choosing one edge of
each colour outside the deleted vertex with degrees at
most two. Eleven edges on eleven vertices force equality
at every degree. Branching on any uncovered edge lists
all partitions of the deleted graph into five rainbow
factors. The programs first count the domains at moving
vertices 0,2,4,6,8. Under the marked graph involution the
domain sizes are equal for members of each moved pair,
since relabeling the entire domain gives a bijection.
Both first deleted vertices are drawn from the smallest
domain pair (ties in increasing order), which minimizes
the first Cartesian product among distinct moving
vertices. The third vertex is from the second smallest
pair; if a triangle closes, the fourth is its partner.
The two fixed vertices are not used in the test. Both
implementations test independent partition choices, one
translating full domains where appropriate and the other
directly regenerating all used physical domains in a
different edge ordering with different branch heuristics.

The exact bounded search splits the ordered free roster
into four disjoint intervals, each rechecked by both
solvers and exact index/digest audit. Lean verifies the
finite normalizer arithmetic only, not the incidence
reduction or computational census and partition searches.

| Free roster interval | Cases | Minimized first pairs | Admissible links | Two-step paths |
|---|---:|---:|---:|---:|
| 0–1417 | 1418 | 11363199 | 70 | 0 |
| 1418–2835 | 1418 | 8939230 | 55 | 0 |
| 2836–4253 | 1418 | 9840592 | 44 | 0 |
| 4254–5668 | 1415 | 9709445 | 49 | 0 |
| Total | 5669 | 39852466 | 218 | 0 |

The two independent rooted implementations agree for all rows.
There are 36 empty smallest domains and 2,864 partitions in the
largest observed domain (checked cap: 20,000). At a fixed deleted
pair (0,1) the domain products sum to 127,742,049. None of the
218 links extends to a two-step path, so all free candidates fail
before closing any triangle or enforcing consistency of anchors.
The seven nonfree classes already fail the earlier local order
bound. This exhausts type 2^5 1^2 and no other involution type.

Run `sh replay.sh` with Python 3, a C++17 compiler and Lean 4.
Set TMPDIR to an isolated workspace directory. The full replay
uses at most two workers and rechecks all four disjoint roster
intervals and their exact matching independent outputs.

The archived primary row logs are split into ordered text files; replay concatenates them byte-for-byte.
