# No robust two-mark replacement for the Q* five-pole relations

This exact all-sizes theorem concerns a local repair strategy for
[Problem 5.1 of Hoffmann-Ostenhof, Zhang and Zhang](https://arxiv.org/html/1711.10614#S5),
not that problem itself.

Take any finite trivalent tree with five distinguished port leaves,
and partition all its remaining leaves into two marked groups A,B.
Identify all A leaves to one vertex and all B leaves to another.
Identify the five ports to one hub for the **cut test only**.
Assume no edge cut of size at most three in this quotient separates
the hub from either marked vertex. Then the set of balanced
nowhere-zero binary two-coordinate assignments at the five ports
which extend to the quotient contains a 4-cycle of minority-pair
positions. Here a balanced five-port assignment has the multiset of
nonzero colors 1,1,1,2,3 up to a permutation of colors. The two
coordinates unequal to the majority form the minority pair. The
assertion is that the graph whose edges are extendable pairs contains
a C4 as a subgraph; it need not be induced.

The implication for the authors' Q* proposed repair is immediate.
Each known cyclic block accepts a relation on five ports equal to a
C5 or a bowtie (two triangles with only a common vertex), which are
both C4-free. Thus neither relation can contain the accepted
relation of a robust replacement with two marked groups. The same
negative conclusion holds for one mark by the separate one-mark
classification. This is a necessary cut test in an actual
cyclically-four-edge-connected expansion, not a sufficiency claim
about realizing girth or all other cuts. Three or more marked
groups and coordinated multi-block substitutions are not excluded.

## Finite compression proof

Represent the three nonzero colors by 1,2,3 in the binary
two-coordinate vector space. Every unmarked branching vertex
uses each color once. Because the total exterior xor is zero,
only the xor received at A needs tracking: if zero, B's is
also zero. All cut lengths below are capped at four, which
preserves the predicate of being at least four.

1. **Off-span branches.** Take the minimal subtree connecting all
   five ports. A rooted binary branch outside it ends entirely in
   marked leaves. For prescribed incoming stem color 1, remember
   the subset of four xor values this branch can send to A; a
   palette permutation similarly gives the subset for each other
   incoming color. Also remember the cut cost in the two scenarios
   where the stem's parent is on side 0 and the two marks are
   opposite (01 or 10). Equal-side scenarios cost 0 (both marks
   with parent) or 1 (both opposite). At a leaf the color flux is
   (p) for group A or zero for B; the cut is its unit edge.
   At a branching vertex, the two child colors are the other
   nonzero values, in either order; unite the two possible XOR
   joins. For a cut choose the vertex's side 0 or 1, pay its
   stem edge if different from the parent, and add the two child
   costs. This recurrence starts with both leaf types and closes
   under pairing; induction over finite trees proves exactness.
   It has exactly 12 reachable states.

2. **Macro-edges.** Suppress degree-two vertices in the port
   subtree. There are three internal branches, with two terminal
   pairs at the ends and a singleton terminal at the middle.
   Each of these seven macro-edges is a chain of zero or more
   stations, with one previously solved rooted branch at each
   station. For a fixed ordered pair of colors at the chain ends,
   remember the possible xor flux into A. For one station the end
   colors p,q must be different, with side branch color (p+q).
   Joining station sequences composes color transfers by matching
   the joined edge color and xoring their A fluxes. Store the four
   clipped cut costs for independent endpoint sides and the one
   scenario (A,B)=(1,0). Reversing all sides gives (0,1). For both
   marks on side 1, equal endpoints on side 0 cost min(stations,2),
   opposite endpoints cost 1, and equal endpoints on side 1 cost
   0. The cut join minimizes the sum over the intervening side.
   Introducing a bookkeeping degree-two vertex when joining two
   station tables does not change color (same on both series
   edges) or cut (same unit mincut as one edge). Starting with
   the no-station identity and closing under right-extension by
   each station gives exactly 66 directed states, representing
   all finite chain lengths.

3. **Monotone deletions and half-tables.** If one mode permits a
   subset of predecessor color/flux possibilities, and each of
   its relevant cut costs is at least the corresponding cost
   of another mode, it can replace that other mode when seeking
   a robust example with C4-free relation. In every larger
   assembly the resulting relation can only shrink and cuts
   can only increase. This dominance argument holds for both
   individual modes and combined half-claws. It leaves 32
   macro-edge modes. Combine each ordered triple of them at
   an end branch, requiring three distinct colors, to obtain
   a half-claw relation from its two physical ports and
   its edge to the middle. For cut tests, minimize over the
   end branch side in each assignment of marks and middle side.
   Retaining nondominated half-states leaves 411. The opposite
   half-claw has the same model, read outward from its two ports
   toward the middle. Arbitrary distinguishable port labels are
   permitted; all target comparisons are invariant under relabeling.

4. **Complete assembly.** Try two half-states and the middle
   port's mode. For every nonempty non-hub set of marks
   (10,01,11) and each side of the middle branch, sum the two
   half-cut costs and the middle-leg cost, and require at least
   four. This implements the terminal cut hypothesis exactly.
   Test all ten minority-pair profiles by the six allowed
   color permutations at the middle branch and check whether
   zero total A flux is attainable. There are 4,749,706 robust
   nondominated assemblies, with 48 different accepted
   relations, and **every relation contains some C4**. If any
   original unreduced state had yielded robust C4-free relation,
   replacing dominated modes/halves by dominators would still
   be robust and C4-free, a contradiction.

The generator calculates the reachable branch and chain summaries
rather than imposing a bound on the size of a physical branch.
The independent companion `two_controls.py` materializes every one
of the 66 reachable chain states, labels all its physical tree
edges directly, and checks every clipped cut entry by an explicit
unit-flow network. All agree with the composition table. These
are exact computational arguments with a written infinite-size
compression proof, not a Lean formalization or a claim of
resolved problem status.

## Replay

    sha256sum -c SHA256SUMS
    python3 twomark_types.py
    python3 two_controls.py
    c++ -std=c++20 -O3 two_assembly.cpp -o two_assembly
    ./two_assembly < two_modes.txt

The intermediate mode table is derived by the first command;
only sources and exact results, not binaries, are shipped.
