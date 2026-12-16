# Arbitrary girth and exact prescribed circuit lengths in physical marked-tree lifts

A marked trivalent tree is a tree with degrees 1 and 3, with each leaf
assigned one of k ≥ 2 labels. Its quotient identifies leaves of each
label and retains the separate edges. Assume every cut separating a
nonempty proper set of marks in the quotient has at least four edges.
For every integer g ≥ 6, there is a cyclically 4-edge-connected simple
cubic graph G of girth at least g whose edges split into a spanning tree
and k vertex-disjoint prescribed circuits S, with the original quotient
and G/E(S) equivalent for nowhere-zero 4-flow existence. Moreover, once
g and the marked tree are fixed, the k prescribed circuit lengths can
be set to **any independently chosen sufficiently large integers**.

Consequently, if a witness to Hoffmann–Ostenhof, Zhang and Zhang's
[Problem 5.1](https://doi.org/10.1016/j.ejc.2019.06.006) with k
circuits exists at all, it exists at every requested girth lower
bound and with any sufficiently large prescribed lengths, at that
same k. This does not prove that even one such witness exists.

## Tree copies and circuit words

Suppress monochromatic cherries if desired (it preserves both the
terminal cut minima and flow equivalence). Each mark has d_i ≥ 4
original leaves: the incident edges at that mark form a terminal cut.
For each original leaf u, attach a nonempty rooted full binary gadget
at its former location with q_u leaves. Give all its leaves the mark
of u and remember their old origin u separately from their mark.
Pruning the gadget by repeated same-mark cherry suppression preserves
all terminal cut minima and both directions of 4-flow existence.
The resulting marked tree is still trivalent and spans G.

Let B=1+3(2^(g−1)−1) and r=4B+1. The graph-theoretic use of these
parameters will be explained below. For a mark with d=d_i old origins,
write them as 0,...,d−1. Take a closed directed walk on this alphabet
by concatenating r traversals of the directed d-cycle, r traversals of
the 2-cycle 0→1→0, and r traversals of the 3-cycle 0→1→2→0,
all based at 0. To attain a requested length L≥r(d+5)+2, append
a traversals of the 2-cycle and b traversals of the 3-cycle, where
2a+3b=L−r(d+5); every integer at least two has this form. Along
this word, a repeated 0 at the meeting of two closed segments is
identified, not an extra origin occurrence. It has length L in edges,
no self transitions, and every used directed arc type occurs at
least r times. Its d-cycle submultiset provides r crossings in each
direction for any nontrivial bipartition of the origins of this mark.

Choose q_u to be the occurrence count of u (nonzero). Assign a fresh
copy to every occurrence, close the circuit on these distinct
physical vertices, and orient its edges as in the word. The circuits
use precisely the leaves, so the graph is simple cubic, and
G−E(S) is the original expanded spanning tree. Contracting the
circuits identifies marks exactly as intended. If only a girth bound,
not a length choice, is desired, take just r rounds of the d-cycle
for each mark. Then every former leaf has r copies and a suppressed
abstract tree of n vertices gives physical order r(n+2)−2. At exact
prescribed lengths the physical order is always 2∑ L_i−2.

## Cuts depend on edge-type counts, not their order in S

Only three properties of the circuit arrangement will be preserved
by the switches: there is one directed simple circuit per mark,
no arc joins two copies of the same origin, and the multiset of
directed origin types is unchanged.

A cyclic cut of at most three edges crosses either zero or two S
edges. Indeed the circuits contribute an even count and the spanning
tree crosses at least once. In the zero case each mark is entirely
on one shore and each shore must contain a mark (otherwise it lies
in the acyclic spanning tree). This is forbidden by terminal
robustness. In the two-S-edge case exactly one tree edge crosses,
so its removal gives both cut shores. If this edge splits a rooted
gadget, the component below it contains only copies of one origin.
Those copies are pairwise nonadjacent in S and so contribute exactly
two S crossings per copy. Exactly two crossings imply just one leaf
in that subtree, hence a singleton shore. If the tree edge is not
inside a gadget, all copies of each origin stay together. Any split
mark gives a nontrivial cut of its basal d-cycle types and so at
least 2r S crossings, a contradiction. No such cyclic cut exists.
In particular G has no bridge, as both shores of a bridge in a cubic
graph contain a cycle.

## Removing shortest cycles by an oriented three-switch

Assume the current girth is ell<g. A shortest cycle uses an S-edge
e_1 because the complement of S is a tree. Each directed origin
type (u-origin,v-origin) has distinct origins and its edges form a
matching: each copy has one outgoing and one incoming edge,
and cannot be both ends for this fixed type. Each cubic graph ball
of radius g−1 has at most B vertices. Choose two other S-edges
e_2,e_3 of the same directed type so that the endpoint pairs are
pairwise at graph distance at least g. Greedily avoid the radius
g−1 balls about the endpoints of the previous choices. At most
four balls debar at most 4B of the same-type matching edges and
r>4B ensures a further choice at each step.

Relabel these three edges in their cyclic order on this one
prescribed circuit as u_i→v_i, indices mod 3. Delete them and
replace them by u_i→v_{i+1}. The old arcs run from v_i to
u_{i+1}; with the new edges the successive remaining arcs permute
the indices by a shift of 2, so there is still one circuit, on
exactly the same leaves. The multiset of directed origin edge
types is unchanged. The new edges are nonloops and are not
parallel to existing edges by separation, and the tree is untouched.

A new cycle of length at most ell containing a new edge is
impossible. Between two rewired edges every path uses only old
remaining edges. Such a path cannot run between two of the
three distant endpoint pairs since its length would be at least
g. Projecting to the three pairs therefore forces an even degree
at each pair in the subset of new edges used, a triangle on these
pairs; a nonempty subset must use all three. Within each pair the
old part of the cycle connects u_i to v_i without e_i, and has
length at least ell−1, since adding e_i would give an old cycle.
Its full length would be at least 3ell>ell. Thus no cycle of length
at most ell is created, and the selected shortest old cycle is
destroyed, as is any other using a deleted edge. Repetition
terminates: at fixed ell the finite number of ell-cycles strictly
decreases, after which the girth rises. All required graph
properties remain invariant at every step. This is an existence
argument, not a practical search for optimal order.

The old quotient may have fewer vertices than the expanded one;
the claim is exact equivalence for flow existence, not
isomorphism to the original. After switching, the quotient of the
expanded tree itself is unchanged. If the quotient has no
4-flow, a 3-edge-coloring of the physical cubic graph would give a
4-flow using the three nonzero F₂² colors; contracting S would
give the forbidden quotient flow. This makes the constructed G
a snark. Conversely, a physical witness to Problem 5.1 gives a
robust quotient by cyclic cut connectivity.

## Scope and replay

[Kochol's large-girth snarks](https://doi.org/10.1006/jctb.1996.0032)
are classical. That result does not assert this compatibility
with a given abstract marked-tree obstruction or preservation
of any fixed number of prescribed circuits with a spanning-tree
complement. No claim of priority beyond the scope and primary
sources checked here. The three-switch argument is written
mathematics, not a Lean formalization. The literal controls
start from a robust five-mark tree **with** a 4-flow, so neither
is an obstruction or a snark.

The C++ periodic-round control uses an independent vertex-BFS verifier
which also checks four disjoint cut paths to each other mark and every
one-tree-edge split. Its all-equal lengths are 256 and girth is eight.
The Python exact-length control uses mixed parities and distinct
requested lengths in two larger cubic graphs, reaching girths eight
and nine, checking terminal cut robustness and every one-tree-edge
split. The fixtures only need enough radius-ell separation for the
switches actually chosen and may use fewer copies than the theoretical
worst-case bound. Girth is checked after all switches by deleting each
edge and independently searching for a shorter alternate path.

    sha256sum -c SHA256SUMS
    w=$(mktemp -d)
    python3 highgirth_fixture.py 64 > "$w/initial"
    c++ -O3 -std=c++20 highgirth.cpp -o "$w/highgirth"
    "$w/highgirth" 8 64 "$w/final" < "$w/initial" | diff -u HIGHGIRTH.log -
    python3 independent_girth.py "$w/final" 8 | diff -u INDEPENDENT-GIRTH.log -
    python3 exact_lengths.py | diff -u EXACT-LENGTHS.log -
