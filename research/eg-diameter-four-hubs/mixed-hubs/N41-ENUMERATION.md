# Order 41 exact exclusion

Use the mixed degree-four/degree-five graph hypotheses of PROOF.md, now
with n=41. The same B2 cut bounds give a W edge, since for nonadjacent
hubs |W|>=13 and the cut has at most 36 edges, and for adjacent hubs
|W|>=18 and the cut has at most 28 edges. If there is any W root x with
t=0, take it as root and all its first neighbors are W. Otherwise take
x at an edge of W and anchor the other endpoint at first branch 0.
The two choices are disjoint coverage modes: t=0 with all first
neighbors W, or t>0 with all first-neighbor members of W necessarily
having t>0 as well.

At any W root, defect is 5+t<=8, so a1=b2=0, a2<=1, b3<=2, and
a2*b3=0. The exact identity leaves 5+t−6a2−4b3 units for 2a3+b4.
One L2 horizontal has the four standard orbits from order 43. It reduces
the L3 slot count at each of its two endpoints by one. For b3=1, each
possible two-slot identification in distinct first branches is tried.
For b3=2, a partition either contains two disjoint two-slot
identifications or one three-slot identification (with three different
first branches). Equal parents cannot supply two slots to one child
in a simple graph. Distinct L2 parents within one branch would give C4.
The code explicitly covers both b3=2 possibilities as well; these can
be ruled out beforehand since t=3 and both horizons are absent, hence
the anchored W neighbor must have t=0. A globally selected t=0 root
cannot have b3=2 in the first place.

For any base through L3, a rim fold using a mixed-branch L3 parent
would create C8 by taking the other first branch for its parent path.
Any two ordinary parents of a rim merge must be in one first branch
and have different L2 parents to avoid C8 and C4. Hence a rim merge
is a double, and is included in the multiset of allowed pairs. All
other child slots at depth3 attach to distinct new vertices. Position
the hubs explicitly by their distinct degrees, and test all L3
horizontals. No orientation/stabilizer assumptions for the two hubs.

The tests of first-neighbor hub distance and all rim logic are the same
as in N43-PROOF.md. The length-5/6 pruning changes only in its numerical
budget: at a W root with an already observed C5, the unique possible
a2 edge is spent (cost six); without an observed C5 the check does not
assume absence of an a2. A C6 corresponds to a pair of distinct
increasing length-three parent paths into one L3 endpoint. Their first
two levels have unique parent paths, and at most one L2 horizontal
cannot join each arm to a common L2 endpoint. If the b3 surplus is at
most K, these pairs number at most binomial(K+1,2): writing contributions
k_i for each L3 endpoint, their total is sum binomial(k_i+1,2), at most
binomial(K+1,2). A simple C5 uses the unique L2 horizontal and its
increasing arms, hence at most one. The code counts signed traversals
twice and divides accordingly. Thus the first-neighbor screening only
rejects genuine defect impossibilities.

All four shards completed and were replayed from fresh extraction,
covering 26,443 base patches and 34,115 ordered labelled hub placements
(10,853,633 recursive states). No row admits a degree completion after
the necessary (C_4), (C_8), and distance tests. Counts are not graph
isomorphism classes. Together with the order-43 and higher exclusions
and the cited external theorem for order at most 40 this completes the
mixed degree-four/degree-five scope, not the general conjecture.

The final generator n41-final.cpp uses identical ordered slot construction.
In single L3 fold charts, the two different first branches are either
branch 0 and another or the two unanchored branches. Internal tree
swaps then give parent pairs (4,6),(6,8) and put the fold at first child
slots (0,4),(4,8). This is valid even in the t=0 case, where preserving
branch 0 is an optional more restrictive symmetry. In the regular
prefix the ordered near-hub assignment, horizontal set, and fold
multiset are each minimized successively under rooted tree symmetries.
With a fixed W edge these permutations preserve branch 0; with t=0
all first neighbors are W, so all three branches may be permuted.
The regular chart also uses the same three-cone counting budget as
the order-43 regular replay whenever there is globally no t=0 root.
The rim-position automorphisms and exact pairwise forbidden-edge
checks are identical to the irregular order-43 replay.
