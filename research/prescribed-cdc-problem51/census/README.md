# Three exact negative searches for the tree-complement 4-flow question

[Hoffmann-Ostenhof, Zhang and Zhang, Problem 5.1](https://arxiv.org/html/1711.10614#S5)
asks for a snark G that decomposes into a spanning tree and a prescribed
2-regular subgraph S such that G/E(S) has no nowhere-zero 4-flow. Their
published figure Q* shows the weaker phenomenon for connected,
non-tree complement. The exact bounded searches and the local synthesis
obstruction here **do not resolve Problem 5.1**.

## 1. Catalogue census up to 30 vertices

For every file through order 30 at minimum girth four from the authors'
[House of Graphs snark catalogue](https://houseofgraphs.org/meta-directory/snarks)
(cyclic edge-connectivity at least four), classify all labelled
prescribed S on the input representative graph, without modding out
its automorphisms. It includes the narrower girth-at-least-five class.
There are no catalogue entries of orders 12,14,16. The exact counts
per order, shown as (graphs; k=1,k=2,k=3,k=4), are:

    10:      1;      10,       0,       0,0
    18:      2;      40,      14,       0,0
    20:      6;      98,      58,       0,0
    22:     31;     361,     373,       0,0
    24:    155;    2144,    2546,       0,0
    26:   1297;   21740,   26521,    3710,0
    28:  12517;  228622,  324696,   87572,0
    30: 139854; 2697610, 4232828, 1480582,0

Every one of those contractions admits a nowhere-zero 4-flow.
The first order where four components are arithmetically possible
at girth four is 30; none occur in this catalogue data at order 30.
No larger orders are claimed in the table.

### Exhaustive subset model and color recurrence

In a cubic graph on n vertices whose complement of S is a spanning
tree with degree-one and degree-three vertices, the leaf count is
n/2+1. Let A be the internal vertices of that tree, B its leaves.
Then A is an induced tree on n/2−1 vertices and every vertex of B
has exactly one neighbor in A. Conversely such an induced
dominating tree A determines S uniquely as the 2-regular induced
subgraph on B. It is sufficient while searching to impose at most
one neighbor into A for all outside vertices: at completion the
degree sum of A gives exactly |A|+2=|B| edges into B, forcing equality.

Start each connected subset at its unique minimum vertex. Maintain
its frontier F of all outside neighbors, and a forbidden set X
of vertices skipped along the current canonical search branch.
A candidate v must be in F but not X and can be included only
if its other outside neighbors do not already meet F. On inclusion,
replace v on the frontier by its newly reached neighbors. On
exclusion retain v physically on the frontier but forbid future
inclusion, so it can still block a second neighbor. A candidate
outside vertex with two neighbors into a connected partial tree
cannot be repaired: if omitted, it violates unique attachment,
and if included, it closes an induced cycle. Thus a valid final
A has an unpruned connected growth path. The least available
frontier choice and its exclusion branch generate every valid A
exactly once, irrespective of alternatives in growth order. The
large fixture search has one additional safe prune: if a forbidden
vertex not yet reached has no nonforbidden neighbor, it cannot ever
be dominated. Its degree into selected A is zero by its being
outside the frontier.

For the quotient NZ4 test, assign each tree edge one of the
three nonzero binary two-coordinate values. At each internal
tree vertex its incident values are exactly 1,2,3 in some order.
Contracting a prescribed circuit imposes only the xor-zero
constraint on the incident colors of its leaves. Root at one
leaf and normalize its edge to color 1 (palette symmetry).
Given a parent color, the two children take either order of the
other colors. For each such assignment the DP joins child
xor-profile sets by pairwise xor. For k marked blocks keep the
first k−1 block sums; the last follows from global conservation.
This decides existence exactly. `independent_small.py` uses
independent brute leaf subsets and literal tree color assignments
through order 20 and matches every count.

An optional companion `unicycle.cpp` replaces the induced tree
A by an induced connected unicyclic A of size n/2. Choose its
unique induced cycle first, once up to reversal, then grow the
rest with the same connected frontier test. Removing one
cycle edge turns the flow constraints into a tree with two
fixed, equal incoming colors of 1 at its ends (palette symmetry).
The exact logs through order 28 found no NZ4 failure of that
shape either. This is a separate reconnaissance target, not
needed for the tree-complement census.

## 2. The authors' literal Q* is not a witness to their stronger question

The 70-vertex, 105-edge graph in [Figure 2, p. 9 of arXiv:1711.10614v2](https://arxiv.org/pdf/1711.10614v2)
was transcribed mechanically from the vector PDF, not eyeballed.
The extraction `extract_q.py` reads the 72 filled small curves
(two duplicate dots) and 105 physical edge segments; the nearest
endpoint-to-center error is below 1.88 PDF points. Each edge end is
matched to the unique nearest dot, dashed strokes identify 25 S
edges, and every vertex has cubic degree. The graph data, not the
figure or PDF, is included as `qstar.json` and `qstar.in`.

Their five dashed pentagons have connected complement of cycle
rank 11 and give a known NZ4-negative quotient. We reproduce this
negative regression independently: remove the 35 bridges of H
to get one 5-cycle block and five 7-vertex theta blocks, each
with five boundary ports. For each block, enumerate the ten
port minority-pair positions and all internal colors; only the
orders of the three nonzero colors are immaterial. On each
5-port balanced word each of the three nonzero colors occurs
an odd number of times, hence its counts are 3,1,1.
The central block accepts exactly five minority pairs forming a
5-cycle; each theta exactly six forming a bowtie (two triangles
sharing a vertex). Now eliminate edge-color variables exactly,
each time replacing its incident relations by their existential
join and projection. The greatest separator width is eight,
and the last enumerated table is empty. This verifies the
previously published negative quotient, not a discovery claim.

In contrast, `large.cpp` exhausts the induced dominating trees
in the same Q*: 3,150 decompositions, numbers by k=1..7 equal
90, 755, 965, 1,180, 0, 160, 0. Every resulting quotient has
NZ4, so this particular known graph does not resolve Problem 5.1.
The large scan allows up to seven blocks and uses 128-bit vertex
sets and explicit xor-profile vectors. It has no search cutoff.

## 3. One prescribed group cannot supply a robust replacement 5-pole

A direct strategy would replace each of the six cyclic H blocks
of Q* by a 5-pole with tree complement, forcing its boundary
NZ4 relation to be a subset of the old block's relation.
Conservation then maps any hypothetical 4-flow after expansion
back to the known old false instance. This packet blocks the
version with just one new prescribed group per replaced block,
in a cyclically four-edge-connected final graph.

Take a tree with five ungrouped exterior leaves (ports) and every
other leaf in one marked group M. Suppress degree-two
vertices in the minimal subtree spanning the five ports. Up to
port permutation the resulting trivalent skeleton is unique:
two branches each with a pair of exterior leaves and one middle
branch with a single exterior leaf. It has seven macro-edges.
Every off-span subtree has only M-leaves, so any nonzero stem
color extends there (assign the two other colors recursively).
The balance at M follows from total xor of the five given
port colors, and introduces no additional constraint. Along a
macro-edge, each off-span attachment forces a local change among
the three nonzero colors. Thus the endpoint condition is equal
with zero stubs, different with one, and arbitrary with two
or more. All possibilities compress to 3^7=2,187 patterns.

A necessary rank condition is that after identifying the five
port leaves with one external hub and all M-leaves with one
mark vertex, the mark-to-hub minimum edge cut has size at least
four. Indeed if a cut of size ≤3 separates the whole marked
cycle from the exterior, that shore contains a cycle after
expansion. The exterior of a Q* replacement also contains
cycles, so a corresponding cut in a valid assembled snark would
contradict cyclic connectivity. Each off-span subtree can be
replaced by a single stem for cut purposes: the stem is a
unit-capacity separator, and the subtree also supplies a path
to the mark. On a macro-edge with both ends on hub side, a cut
minimizes its cost at min(stub count,2); with opposite ends the
cost is one, and with both ends on mark side zero. This proves
that truncation at two preserves the terminal minimum cut,
as well as preserving the color relation.

Of the 2,187 patterns, 461 have cut four and 1,583 have cut
five. **Every one of these 2,044 robust modes contains a 4-cycle
in its accepted minority-pair relation.** Both the 5-cycle and
bowtie are 4-cycle-free, so neither can contain any of these
relations under any permutation. `one_mark.cpp` uses unit edge flow to
compute the cuts and enumerates the colorings at the three
branches. `verify_one_mark.py` independently uses all eight
branch-side choices and precomputed seven-bit difference
profiles. Both give the same exact counts. This result is
local to replacing Q*'s individual blocks with one added
marked cycle; it does not exclude multiple marks, coupled
replacements, or other solutions.

## Source replay

The public upstream catalogues are **not redistributed** here.
`UPSTREAM.sha256` pins every read file. Fetch them with the
commands in `replay.sh`; running `sh replay.sh` then verifies
the source hashes and every displayed log. The Q* figure
extraction additionally uses the PyMuPDF `fitz` module; the
remaining checks need only Python 3, a C++20 compiler, gzip
and SHA256 tools. Source outputs contain neither software
binaries nor a copy of the upstream article.
