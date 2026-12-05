# Seven fixed matching colors: distinct-six-cycle support census and bounded rooted exclusions

In the unsigned elation semibiplane model, consider a
fixed-point-free local involution of a derived K12 one-factorization
fixing seven matching colors. Its four remaining colors form two
pairs. After collapsing the six transposition pairs, this packet
considers the case where each pair has a six-cycle support and the
supports differ. It gives independently checked exact residual
skeletons and parity rank for all nine support orbits, and exact
rooted exclusions only for the selected masks in `TARGETS`. No
full seven-fixed or order-12 plane conclusion follows.

## All nine support and skeleton types

A moved color cannot use a transposition or both physical edges of
any correspondence between blocks, because either would also
occur in its conjugate. Each support is consequently a simple
spanning 2-factor. The earlier general f=7 reduction, replayable
here as `supports.py`, generates all support pairs independently
from edge subsets and permutations of cycle templates. It counts
exactly nine unordered support orbits with two distinct six-cycles.
Fix the first cycle's bit mask to 1880, ordering edges lexically.
The nine second masks and counts follow.

| Second mask | Labeled residual fillings | Normalized skeletons |
| --- | ---: | ---: |
| 1940 | 61 | 17 |
| 2956 | 79 | 15 |
| 4920 | 77 | 26 |
| 5010 | 130 | 71 |
| 6324 | 326 | 186 |
| 6801 | 221 | 142 |
| 6921 | 130 | 53 |
| 13571 | 268 | 71 |
| 14467 | 599 | 118 |
| **Total** | **1,891** | **699** |

Each collapsed edge has residual alignment multiplicity two minus
the number of supports on it. Each fixed matching uses a set of
transposition loops, and matches the remaining blocks. The loop
sets partition six into even parts (6), (4,2), or (2,2,2).
The two independent residual generators choose loop-free matching
copies in nondecreasing order, or enumerate each allowed
matching's multiplicity by a separate recursion. They verify
literal equality of the complete normalized skeleton lists for all
nine support masks, not merely counts.

## Alignment space and support swaps

On an oriented cycle, let t(v) be the endpoint bit of the first
moved color's outgoing edge at v. Its incoming edge uses the other
bit, so the alignment on u→v is t(u)+t(v)+1 mod 2. For a
six-cycle the six alignments have even XOR. They reconstruct the
matching from one start bit, whose two choices only exchange its
two moved colors. Thus neither support has a relative phase.
An edge shared by both supports uses complementary alignments.
In the first-alignment description, the two distinct cycle masks
give independent linear constraints; one equation has its constant
shifted by the shared-edge parity. Fifteen alignment bits minus
two constraints and five star gauges give 256 normalized bits
assignments before duplicate-color exchanges. This rank and raw
enumeration count are separately checked for all nine support orbits.

The union is connected, so a cut trivial on the support union is
constant. Duplicate fixed colors have masks outside that union,
with disjoint edge sets, so they act as independent toggles modulo
gauge. The primary rule acts on bit positions and complements the
first-alignment bit exactly on shared edges if the support labels
exchange, adjusting the first fixed-color occurrence on uncoupled
edges. Its output is checked at every normalized state against
physical endpoint relabeling. The alternate physically expands the
sets of twelve-point matching edges, relabels all endpoints,
re-extracts the color pairs and normalizes in a second star gauge.
Complete orbit histograms agree for the selected rooted cohorts; a
nonfree orbit lifts to a local automorphism outside the common flip,
excluded by the previous bound |Aut|<=2.

## Literal and rooted checks

In the unsigned model
([Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf)),
each deleted vertex must provide a partition of the remaining
complete graph into five rainbow 2-factors. Every row and column of
an overlap table between two distinct deleted classes must permute
(1,2,2,2) according to equality of the root anchors. Forgetting
their actual names is a relaxation. Both circuits enumerate exact
rainbow domains and covers with independent indexing and branch
rules, opposite deletion orders, and direct versus translated
partner domains. The translation only uses the factorization
involution, not an extension to the plane. Independent literal
checks validate not only the indices but also the actual K12
factorization, two distinct six-cycle supports, and seven fixed
colors in every row.

Exact selected-mask exclusions total **7,250**.

- **2956**: all 1,568 free representatives from 15 skeletons excluded. Primary: 0 empty, 1,564 exact zero pairs, 4 fallback; 20 links, 3 paths, 0 triangles, no four-way survivors. Alternate: 3 empty, 1,561 exact zero pairs, 4 fallback; 20 links, 3 paths, 0 triangles, no four-way survivors.
- **1940**: all 1,258 free representatives from 17 skeletons excluded. Primary: 1 empty, 1,254 exact zero pairs, 3 fallback; 14 links, 0 paths, 0 triangles, no four-way survivors. Alternate: 2 empty, 1,253 exact zero pairs, 3 fallback; 14 links, 0 paths, 0 triangles, no four-way survivors.
- **4920**: all 4,424 free representatives from 26 skeletons excluded. Primary: 0 empty, 4,415 exact zero pairs, 9 fallback; 75 links, 0 paths, 0 triangles, no four-way survivors. Alternate: 0 empty, 4,415 exact zero pairs, 9 fallback; 75 links, 0 paths, 0 triangles, no four-way survivors.

Run `sh replay.sh` with Python 3 and a C++17 compiler. The full
structural support and skeleton controls always replay; only the
selected masks have rooted searches in this packet. No new Lean,
publication-priority, or plane-existence result is asserted.
