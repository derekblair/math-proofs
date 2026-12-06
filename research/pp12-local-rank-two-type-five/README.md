# No type-5 rank-two action on a derived order-12 factorization

The type-5 action is an elementary abelian order-four vertex group G
on K12 with one regular 4-orbit and four 2-orbits, two each with two
different line kernels. It was the smallest unscreened type in the
rank-two census. This packet excludes it fully for a derived
factorization of an order-12 elation semibiplane. It leaves the two
other rank-two types explicit: three regular 4-orbits, or two
regular 4-orbits plus two 2-orbits of equal line kernel. It does not
settle arbitrary involutory order-12 planes or general existence.

## Normalizer pruning using the earlier local order bound

The previously checked local symmetry exclusions bound the entire
vertex automorphism group of every derived order-12 K12
one-factorization by 4. Therefore in the presence of the marked
G≅F2², the full automorphism group of a viable root factorization
must be exactly G. In particular the stabilizer in N(G)/G is trivial,
where N(G) is the normalizer of this marked vertex group. This is
a consequence of earlier unsigned exclusions; it does not assert
that the marked action extends to the quotient or preserves any
chosen rainbow partitions.

The regular orbit is unique; model it by elements 0,1,2,3 of F2²,
coded in two bits. Model the other orbits by pairs 4–5, 6–7
(kernel line span(1)), and 8–9, 10–11 (kernel line span(2)).
Every normalizing relabeling acts by a common linear automorphism
of G conjugating translations. Since it preserves the multiset of
line kernels, it either fixes both basis vectors or interchanges
them. The two orbits of each equal kernel can be freely ordered
in their target sector. The image of a base point of each orbit
is free. This gives |N(G)|=2·(2!)²·4·2⁴=512.
The four choices of image of the regular orbit's zero are exactly
removed by applying a common G translation; therefore |N(G)/G|=128.
The model's 128 normalized vertex permutations are independently
checked for distinctness and compatibility with translations in Lean.

A normalizer element induces a permutation of the eligible
matching-orbit IDs. Translations in G fix these IDs individually.
In the exact catalog the induced 128 permutations are distinct;
the independent explicit-coordinate generator checks this too.
Thus a nonidentity stabilizer in this quotient action exhibits
an actual vertex automorphism outside G. Discarding the nonfree
normalizer orbits is therefore justified before any rooted test.

## Complete free roster

Generate every perfect matching by pairing the least unused vertex
with every possible mate. Its G-orbit is eligible iff its distinct
matchings do not repeat any edge. An invariant factorization is a
disjoint union of such eligible matching orbits covering all 66
edges. The primary algorithm uses their supports in the 23
edge-orbit coordinates, chooses an uncovered edge at each branch,
tests the complete exact covers, and keeps a canonical representative
of each normalizer orbit. At each retained representative it
computes the stabilizer size and keeps only size 1 for the rooted test.

| Quotient stabilizer size | Labeled factorizations | Marked normalizer orbits |
|---:|---:|---:|
| 1 | 27648 | 216 |
| 2 | 45312 | 708 |
| 4 | 7680 | 240 |
| Total | 80640 | 1164 |

For an independent check, separately construct both the four
translations and all 128 normalized normalizer vertex maps in literal
coordinates, enumerate all eligible matching orbits in physical
66-edge coordinates, and count raw exact covers by a different
branching rule. This independent circuit tallies the stabilizer size
at every raw leaf, without canonical pruning; the displayed
labeled column is its direct output. Independently verify the 216
submitted free representatives are valid and their normalizer
orbits are pairwise disjoint of size 128; the sum 27,648 matches
the independently counted total number of free labeled covers.

## Unsigned incompatible rooted partitions

For the unsigned block model see
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
The 12 incident columns of a fixed root row are the vertices of
K12, one per column class. Rows outside the root's own class
identify with unordered pairs of these columns. Each outside
row class gives a perfect matching and hence an edge colour.
For each class j, each nonroot column of class j meets one of the
five other root-class rows (its anchor). The remaining incidences
form a rainbow 2-factor on K12−j; each vertex degree 2 follows
from the two incidences common with the corresponding root
column. The five factors partition K12−j by the permutation blocks.
Two nonroot columns of different classes have two common
incidences, including an anchor iff their anchors are the same.
Therefore any pair of these partitions must have a 5×5 overlap
table with every row and column a permutation of (1,2,2,2,2).
No compatibility of local symmetry with partition choices is used.

Exhaust each rainbow 2-factor by selecting one edge of each
colour, excluding the deleted vertex and capping all degrees by
2. Eleven edges on eleven vertices force every degree equal to 2.
Exhaust partitions by descending on a covering factor through
an uncovered edge. Test all compatible choices across the three
separately regenerated deleted classes 0,1,2. There are 103,676
rainbow factors and 34,843 partitions at deletion 0, 6,374,781
0→1 pairs, 125 admissible links, and six two-step paths, none
closing at 0→2. Two complete implementations regenerate the
domains directly in different edge coordinates and using different
branching orders. Thus every free roster member is impossible
as a root and every nonfree member is forbidden by the prior
local automorphism bound. This exhausts type 5.

The replay uses Python, C++17, and Lean. Lean checks finite
normalizer model arithmetic, not the incidence proof or large
census and factor-partition searches. Set TMPDIR to an isolated
workspace directory.
