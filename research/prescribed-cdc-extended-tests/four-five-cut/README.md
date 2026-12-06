# Prescribed four-circuit 5-CDC across disjoint 4- and 5-edge cuts

Let G be a bridgeless cyclically four-edge-connected cubic graph.
Let S consist of four vertex-disjoint prescribed circuits and assume
H=G−E(S) is a spanning tree. Suppose a cut of size four or five is
disjoint from S and separates two prescribed circuits on each shore.
Then **G/E(S) has a nowhere-zero 4-flow**. Consequently G has a
prescribed 5-cycle double cover by [Hoffmann-Ostenhof, Zhang and
Zhang, Theorem 3.1](https://arxiv.org/html/1711.10614#S3).

This is a structural four-component case, not the full conjecture
nor a claim about cuts that meet S. The 2019 result for the general
tree-complement class has k≤3; [Li, Hao, Luo, Zhang (2025),
Theorem 1.6](https://www.sciencedirect.com/science/article/abs/pii/S0012365X25001232)
uses floor(ε(H)+(5/2)k)≤8, whose left side here is 10.

## Reduction to two marked forest shores

For each shore, the induced portion of H is a forest, and every
one of its components has at least one cut port because H is
connected. Attach a dummy leaf to its side of each cut edge to
record its port. All other leaves of the local forest are on
one of the two prescribed circuits, and are marked by one of
two labels, A and B, before the prescribed circuits are
contracted. Actual degree-three vertices of H stay trivalent.
A degenerate component consisting of one marked leaf with its
port is included.

To study the quotient, color each tree edge with 1,2,3 (nonzero
vectors over the binary two-coordinate space), with conservation
at internal vertices and zero total flux at each marked group.
The balanced port relation consists of exactly the port assignments
which extend with these conditions. For the cut test identify all
port leaves to a single outside hub. For each nonempty subset of
marks, the cost of separating that subset from the hub is at least
four: otherwise replacing the marks by their full original
cycles gives a ≤3 cut with a cyclic side, and the outside contains
the other shore's prescribed cycles. That would contradict
cyclic four-edge-connectivity. This robustness constraint is
necessary; no converse about physical cyclic connectivity is used.

Mark B's balance is forced when mark A is balanced and the
boundary xor is zero. The exact finite-state compression tracks
the attainable xor flux into A and all cut costs capped at four.
The included two-mark generators derive 12 rooted branch types
and 66 directed macro-edge types by closure. A branch off the
port hull stores the fluxes for stem color 1 (other colors by
permutation), plus its two mixed mark-side cut costs. A
macro-edge stores for each pair of endpoint colors a flux set,
four mixed mark-side minimum cut costs, and the number of
attached stations capped at two (the equal-mark scenario).
Branch pairing joins either order of the other two colors and
chooses the cheapest new branch side; chain composition matches
an intermediate color, sums flux by xor and minimizes over the
intermediate side. A full proof of this finite compression and
the 5-port connected case is also contained in the separate
two-mark 5-pole packet. `two_controls.py` independently enumerates
physical boundary colorings and computes cut costs for one
explicit representative of every reachable macro-edge summary.

When component shapes have 3,4,5 distinct ports, suppress the
degree-two vertices in the component's port hull and attach
macro-edge summaries. The only shapes needed here are a
3-port branch, a 4-port tree of two adjacent branches and a
5-port tree of three consecutive branches. A 1-port component
is a rooted branch, and a 2-port component is one macro-edge.
Combine the component fluxes by xor independently; combine
their cut lengths by sum for each forced mark-side assignment.
On two forced marks opposite the hub or on separated sides,
the three mark-side assignments are (10),(01),(11).
The cut condition requires all three sums at least four.

Dominance is used in the C++ tables: restrict the attainable
color/flux relation and increase the cut-cost vector, choosing
one of finitely many nondominated summaries. These changes
can only decrease the accepted profile set and increase the
minimum cuts. Thus proving a universal lower bound for all
robust nondominated assemblies proves it for every actual
size and assembly. The Python fragmented-case tables use all
reachable primitive summaries and no such pruning. Port
symmetry is used only to count unordered components in
identical shape classes; the claimed relation sizes and
universality are invariant under this permutation.

## Exact intersection bounds

* At four ports there are four balanced patterns, up to a
  common permutation of nonzero colors: all equal, or two
  equal pairs in any of the three partitions. For a local
  forest with one or two components, the robust relation
  contains at least three patterns, for either 2-component
  distribution (3+1 or 2+2). For three or four components it
  contains all four. The cut joins the shore forests into one
  tree with four edges, so their component counts sum to five:
  1+4 or 2+3. One side therefore accepts all patterns and the
  other accepts a nonempty set.
* At five ports there are ten balanced patterns. Their color
  multiplicities are 3,1,1, so the two minority positions
  characterize the orbit. The following exact lower bounds
  apply independently of port labelling:

      Components  Port distributions             Accepted count at least
      1           5                              4 (a C4 of minority pairs)
      2           4+1, 3+2                       6
      3           3+1+1, 2+2+1                   7
      4           2+1+1+1                        7
      5           1+1+1+1+1                     10

  The counts sum to six across a 5-edge cut: 1+5, 2+4 or 3+3.
  The two lower bounds sum to more than ten in every case.
  Their profiles therefore intersect after matching the
  physically corresponding cut ports.

The chosen orbit represents actual assignments on both sides
because simultaneous color permutation preserves every
constraint. Pick one representative word and glue the two
nowhere-zero flows across the cut. All marks and all physical
edges of the quotient are covered. This proves the theorem.

## Physical controls and scope

`cut-fixtures.json` is literal graph-theoretic data from two
decompositions of input #5 in the selected public scan: the
second entry of the
[order-44 cyclically-four-edge-connected oddness≥4 bank](https://houseofgraphs.org/data/snarks/oddness4/snarks_44.04.oddness4.cyc4.g6).
Both drawn cuts split two circuits from two. A direct verifier
checks cubic degrees, tree, prescribed memberships, cut
sizes and cyclic four-edge-connectivity by deleting every
subset of up to three physical edges. It independently
constructs binary tree flows, then explicitly constructs and
checks a prescribed circuit cover with each physical edge
used twice. It verifies a four-cut 3+2 component example and
a five-cut 2+4 example. The computational general theorem has
a source replay and a written all-sizes compression proof; it
is not formalized end-to-end in Lean.

## Replay

    sha256sum -c SHA256SUMS
    python3 twomark_types.py
    python3 two_controls.py
    c++ -std=c++20 -O3 two_assembly.cpp -o two_assembly
    ./two_assembly < two_modes.txt
    c++ -std=c++20 -O3 four_assembly.cpp -o four_assembly
    ./four_assembly < two_modes.txt
    python3 fourpole_forests.py
    c++ -std=c++20 -O3 five_frag_assembly.cpp -o five_frag_assembly
    ./five_frag_assembly < two_modes.txt
    python3 fivepole_fragments.py
    python3 verify_cut_fixtures.py
