# Six marks, one common edge: mono/five against three/five

Consider the cubic-tree multigraph obtained by identifying leaf labels (marks).
The tree has no unmarked leaves, and every edge cut separating the marks
nontrivially has size at least four (the paired cut reduction uses this
assumption). At the sides of one tree edge, let the proper exterior supports
be (1,5) and (3,5), respectively, with both unions equal to all six marks.
The artifact tests the finite colour and cut deductions below. This is
neither an all-six theorem nor a resolution of the original Problem 5.1.

Normalize the singleton to x=0 and its five-label companion to all other
labels. The opposite three-label arm must contain y, the one missing label
of its five-label companion. For y=x, there is one orbit. Otherwise either
x is in that three-label arm or not. Relabel the two different-omission
orbits to (y, three-support)=(1,{0,1,2}) and (1,{1,2,3}). The finite
geometry proof in ordinary Lean checks these cases and their distinction.

The 2/3/4 and 5 catalogues, cut algebra and rich reverse-cover theorems
are specified in the previously frozen six-mark one-edge packets. A true
pure pair translation stabilizer on an exterior lower profile lifts a
flow from the already settled five-mark quotient by merging that pair;
thus only the residual input catalogue must be considered. Finite old-five
profiles have no full horizontal line. A full vertical line is allowed.
The exact finite old-five no-horizontal catalogue consists of 12,445
canonical rows; its full thin subset has 3,257 canonical rows.

**Scope:** all three E/G shapes are covered, with at most one common
edge and no new statement for longer common cores. The case proofs use
finite upper envelopes, not a claim that every input row or coarse
candidate is realized by a physical tree.

## Exact mechanisms

Assign colour A to the central stem. Orient palettes so the mono leaf has
B, possible by swapping B/C on the entire tree. At both ends its opposite
five-support input uses the same cyclic palette on the A-normalized old
load, while the three-support input uses the other cyclic palette. A
matching physical total therefore gives one old five-load through a
bijection from vectors with digit B at label x. If opposite load has C
there, global B/C conjugation first turns it into B. Digits 0 and A are
not matchable at x. The old five input uses a 256-bit space; when it is
unknown, deleting both old tau-related matched loads imposes its
known tau stability. For distinct missing labels the relation need not
be invertible, so compute the inverse as a preimage, not as a permutation.

For cuts both coordinates of a frontier pair are kept, not independently
optimized. For each old-five cut and both placements of its omitted
label the same upper pair must admit a contribution that satisfies both
full constraints. Degree 4 clipping and subtraction from 4 gives exact
lower requirements for each coordinate. Superset masks and upward
upper caps are safe for rejection, not realizability. The literal Python
control reconstructs 768 physical vector intersections and demand
frontiers independently, including complement/swap when the old-five
reference mark is on the opposite shore.

For same omission, the only appearances of x are the singleton and
opposite three-support arm. The singleton gives 1 in the same prescribed
side, so its companion requires a bound of at least 3 on the outside
parent placement. Exactly nine catalogue rows can do so. When both
five arms are thin, proceed from five-minimal colour subsets governing
upper-cut unions to exact assigned cohorts. Every actual row is assigned
a deterministically chosen lowest tuple (-cardinality, lex-row); each
permutation and cap is transferred into the associated cohort. 476,015,130
coarse tuples generated 5,076 candidates; 16,583,130 true probes yielded
150,345 disjoint color pairs and zero surviving cuts.

With different omissions and both thin, use the six three-support minimal
colour subsets, maintaining conservative cuts over each owner family.
Get an unknown-five mask by taking the complement of all matchable
colours. The subset trie tests necessary thin existence from lower
five profiles; removing a rejected row is monotone. Canonicalizing
the unknown mask and transporting *both* cut coordinates permits testing
all 298,615 literal thin rows. Surviving coarse rows are restored to exact
three- and known five-root owner cohorts. Restoring the two geometries
tests 147,774,324 + 24,603,464 actual profile pairs. Among them 3,217,863
+ 609,045 do not match in colour, and all fail at least one necessary
paired-cut condition.

When both actual five arms contain a horizontal line, earlier arbitrary
depth promotion results apply: mono plus H contains a full six-support
vertical line, and non-mono plus H, when including the omitted mark, has
a full six-support horizontal line. These intersect. Otherwise choose
the known finite no-horizontal old-five branch. For each terminal mask
the unknown rich branch can descend through the previously verified
one-rich-child closure until its first rich birth. Use literal known
loads, overapproximate each necessary inverse cut frontier independently,
test the old cut scalar gate, then run complete root/advected cap reverse
coverage. For same omissions this gives 131 literal targets, 214 reverse
states and 260,970,777 literal birth proposals; of the 1,142 color
containments none satisfy the accumulated paired cuts.

For different omissions, process each of the two possible known
no-horizontal directions. Render every canonical known no-H profile in
all 120 mark labellings, then take the stabilizer fixing the roles of
x, y and the other distinct slots needed for this shape. The output
includes all 321,434 target/cohort rows; use the six lower three-support
profiles with upper-cut owner unions for the initial run. The 51,039
distinct literal root masks give 25,350 canonical roots and 45,085
reverse states. The terminal cover performs 20,822,791,858 logical
literal proposals, gives 134,545 color inclusions, and permits 23,368
coarse cap checks within only 54 initial roots (none advected).

The backtrace marks every predecessor of every cap-compatible birth
state on the conservative colour graph, ignoring additional cut
requirements when marking. Thus a genuine obstruction must use one
of the 54 marked roots, even if its rich birth is not at the root.
For each retained root we restore every exact three-support owner
and paired cuts, retaining the same finite no-H five profile; the
refined color mask is verified a subset of the coarse one. Only 368
coarse rows qualify; their 6,800 exact owner probes give 1,988 gated
rows and 860 distinct roots. Re-run full reverse closure: 501 canonical
roots, 1,980 reverse states, 1,562,170,802 logical exact literal
proposals, 123,137 exact colour inclusions and no sighting of a
cap-compatible birth, either at an old root or after reverse propagation.

The terminal bitmap indexes the births using each possible forbidden
old load, exactly subtracting all of these from candidate blocks.
Ordinary Lean proves the equivalent subset criterion and the cap/mask
envelope monotonicity; 16,798 coarse + 1,187 refined full direct 64-birth
block calculations independently cross-check the bitmap. Cached
translations are also compared with the original inverse routine on
a fixed stride. All 71,459 cap stabilizer transports of the pinned
catalogue, including 65,001 for rich rows, are tested explicitly:
no transformed cap is lost when labelled copies of the same birth
profile are deduplicated.

## Replay

Build and run `./replay.sh FIVE.txt FOUR.txt` with C++20, Python 3,
and Lean 4.27 (override `CXX` and `LEAN` if needed). Both required inputs
are hash-pinned public-research catalogue products already generated
by the four-mark and five-root source recipes. The exact closed finite
cases here use C++ and independent literal fixtures; Lean checks the
shape orbit, not a kernel-elaborated universal graph theorem.
