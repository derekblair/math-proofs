# One special atom for the remaining three-shared splits

This is an exact analysis of the 20 residual rooted interfaces for a
proper split sharing three of six marks. The smaller half has four
active labels: shared labels 0,1,2 and an exclusive label w. The
ordinary other half has five active labels. Restrict the smaller
half's boundary load choices to those balancing w; for cuts,
minimize separately over the two possible sides of w. This produces
an exact flow interface and an exact cut interface for the other
five labels after w is hidden.

Treat the entire smaller half as a single special atom, attached by
its real stem. Other branches are literal rooted trees in five
labels. There is exactly one special atom, so a fork combines two
ordinary branches or one ordinary and one special. This preserves
the normalized palette rule and the exact XOR profile. Gluing a
zero-loaded configuration at any remaining split lifts to a flow
on the actual six-mark quotient, because the atom boundary was
conditioned on w's load being zero, and the selected boundary point
is one realized by the actual smaller half.

All mark cuts of the compressed five-label system still have
clipped size at least four: for a given cut, the minimizing choice
of w's side extends to a cut of the original six-mark quotient
separating the same two still-visible marks. The cut envelope
program propagates the two complementary cut minima per mask in
the same way as in the established five-mark proof.

The rich-birth re-rooting proof still works with the atom. The
atom is a thin leaf in the pseudo tree (at most 15 points, fewer
than the 16 needed for a full row or column), its profile is
nonempty and invariant under the normalized palette swap, and all
forks away from it obey the same equations. A rich descent never
needs to pass into its interior. Thus any compressed no-flow tree
has a split whose two halves are thin or one-level rich births,
with exactly one of those two rooted halves containing the atom.

Pure K_ij pruning on a pair of the five visible marks is sound,
but cannot be justified just by pretending the atom is an ordinary
leaf. Instead, merge i,j in the original SIX-mark tree (leaving w
untouched). The actual robust five-mark theorem gives a flow after
the merge, naturally balancing w. Restrict to the conditional
interface and pull back; the two halves' discrepancies lie in
K_ij. Translational invariance on either normalized half cancels
the discrepancies. At a fork such invariance is inherited as
usual. Thus all retained thin ordinary and special branches may be
generated omitting rich and pure-K ancestors. Likewise, when
checking a terminal split, the palette hull of the two normalized
profiles' sumset must project fully after merging any pair of
visible marks: apply the UNPINNED relative five-mark theorem in
the actual merged graph, with w's demand zero, and any balanced
loads on the other four labels. This only implies a palette hull
projection condition, not a pinned-stem one.

The ordinary side cut data come from the independently audited
3,796 thin plus 48,011 rich-birth finite table for five marks.
For the special side, special.cpp saturates the mixed thin profile
closure (one special child + one ordinary), and special_cut.cpp
checks that closure in cardinality order, adding one-level special
rich births and propagating complementary cuts. Distinct special
inputs are allowed individually, never together. The 20 explicit
atoms are generated deterministically from the audited 2,871
four-mark rooted states by special_seeds.py.

## Completed census and a one-rotation contradiction

The mixed thin catalogue closes at 2,348 profile orbits, in
770,581,405 nontrivial ordinary-by-special products. The cut checker
revalidates all those products and generates 41,707 special rich
birth orbits. The terminal split search covers 687,678,181 disjoint
pairs. Only SIX pass the necessary cut gates, and every one has a
SPECIAL rich birth opposite an ORDINARY thin half. Their sizes are

    (252,4), (254,1), (254,1), (254,1), (254,2), (255,1).

There are no cut-possible split pairs with a special thin side.
The additional merged-projection filter retains all six, so it is
redundant for this proof; the proof needs only the ordinary
five-mark theorem (for pure-K pruning and applicable caps), not
the full relative five-mark extension.

If an actual compressed noflow tree existed, choose a thin-or-birth
split by the rich-birth argument. From the census its special side
must be a rich birth of one special thin branch and one ordinary
thin branch, opposite a second ordinary thin branch. Re-root at
the special thin branch's stem. The special side is now thin, and
the other side is an ordinary fork of the two ordinary thin
branches. If this ordinary fork is full or pure-K, the original
six-mark quotient flows by the established conditions; otherwise
it is thin or an ordinary rich birth. The rotated cut remains
robust and profiles are disjoint under the noflow assumption.
That gives a forbidden cut-possible row with special thin side.
This contradiction proves every residual case. Combined with
the 268 direct cap replacements and the overlap-two theorem, all
robust six-mark quotients with a proper split sharing at most
three labels have a nowhere-zero four-flow.

## Consequent residual topology

For each mark let H_i be the minimal tree subtree spanning all its
leaves. A proper split is one with an exclusive mark on both
sides. A possible six-mark obstruction now has one of two forms:

* All H_i intersect at a common vertex.
* Exactly one pair H_i,H_j is disjoint. Every proper split lies
  on their connector path, and all other four H subtrees contain
  that whole path. Side branches along the connector have none
  of the two exclusive labels.

Indeed if H_i,H_j are disjoint, every edge on the unique shortest
connector cuts all i-leaves off from all j-leaves. It is a proper
split, so it must share at least four labels, namely all the other
ones. This forces their subtrees to contain the connector including
its endpoints. A second disjoint pair would then meet on that path
or its endpoints, contradiction. Conversely any proper split
separates a disjoint pair, and the only edges separating the pair
are their connector. If no pair is disjoint, the common-vertex
claim is tree Helly: root the tree, select a subtree whose nearest
vertex x to the root is deepest, and for any other subtree choose
one common point with the selected subtree. On the root-to-common
point path the nearest vertex of the other subtree is above x,
so x lies in that subtree as well.

The six-mark case remains unresolved without a proper split or
when the only proper splits share four labels.

## Replay

Run the repository replay command below. The ordinary cut-frontier table
is literal input from the independently audited five-mark
closure; its earlier proof checks that table with exact C++ and
the complementary-frontier arithmetic in Lean. This analysis
propagates the mixed frontiers independently and checks every
disjoint terminal pair. special_rows.py independently checks
the six terminal rows, including profile types and palette-hull
merge projections, using direct palette recoding. The graph
transfer and large computation are not end-to-end Lean.

Repository source-only replay, from the repository root:

    bash research/prescribed-cdc-six-proper-overlap-three/replay.sh

This regenerates the large ordinary and special profile files from
the previously published source and checks their exact hashes.
No generated table or directly executable package is required.
