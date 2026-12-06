# Zero-incoming-excess deficit-16 multi-branch proof

## Exact domain and normalization

Fix an oriented tree on 31 vertices, with a vertex p having 15 incoming
branches, each an in-leaf. The other 15 vertices constitute outward
branches, which include a reserved out-leaf of p. The shape label lists
the orders of the remaining outward branches, a multiset of sum 14.
The target host is an arbitrary tournament on 59 vertices.

Every branch is described by a recursively sorted multiset of signed
rooted child words. Enumerate all branch words by their order; for
repeated orders choose nondecreasing catalogue indices. Add 15 in-leaves
and the reserved out-leaf at p. For the selected shapes p has ordinary
degree greater than 15, no opposite sign meets the qualifying threshold,
and no distinct vertex could be qualifying: two qualifying vertices
would have ordinary degree sum at least 32, but two vertices of a tree
of order 31 have degree sum at most 31. Consequently distinct sorted
signed outward forests give disjoint strict reversal classes. This
remains true for every larger order reached by adding in-leaves at p.

The previous weighted catalogue groups rooted trees by attached leaf
count and recursively retained positive child labels; rooted trees with
the same labels have the same initial surplus and right queue after
any directed arm. The literal old test uses the same universal bound
table and leaf refinements, center test and directed-arm choices.
Thus it identifies the same previously counted failure sets, not just
the same cardinalities. In particular 4+10 exhausts 26*216598 =
5,631,548 signed pairs, 819,320 of which fail the old right test.

## Direct certificates

Let s be the size of a job and u its proved unavoidable host bound.
The literal refinement improves u whenever a directed spine in the
branch meets both left and right length requirements using the
leaf-sensitive bounds of the off-spine components. These job bounds
are the proved local tree bounds and directed-spine packing from the
prior Sumner packets; negative values are rejected. The small-order
universal bound table is inherited from the earlier verified #234
outward calculations. All internal refinement jobs have order at most
9 in the 4+10 shape (and no more than 9 in the other included shapes).

A directed outward arm begins at p and places h vertices consecutively
in a median order of the tournament. Let a branch component attach at
one of those vertices, at distance d from the exterior lane in which
the component is to be packed. In an exterior lane of width W, the
feedback inequality gives at least floor((W+d+1)/2)-d suitable
neighbors in that lane, even if all intermediate central neighbors
have the suitable sign. For previously placed prefix P before the job,
it suffices that W >= 2(P+s)+2(u-s)+d-1. Choose one fixed queue in
decreasing order of 2(u-s)+d. Since components are unrooted unavoidable
in the chosen neighbor sets, every component root is attached in the
required direction. The median inequalities hold regardless of the
central chords.

On the left p is first on the arm. Put all left off-arm jobs ahead of the
15 in-leaves at p, sorted as above, with the leaves last. An off-arm
left job of order s attached at index i >= 1 on the branch arm has
s+i at most the selected outward branch's order, hence <=10.
As u<=2s for all job sizes involved, 2(u-s)+i<=2s+i<=19.
Therefore each such prefix is safe in the left width 2*A-1, where A is
the left component mass including the 15 p leaves. Those leaves have
offset zero, ensuring the same width at every remaining prefix.

On the right the implementation stores each job's attachment index i
and uses offsets 2(u-s)-i; the missing term h-1 in d=h-1-i is common.
Thus the tested predicate 2(P+s)+2(u-s)-i<=2*B for every right prefix,
with B the total right component mass, permits width 2*B+h-2.
A right reserved singleton is always present. The two exterior lanes
and core take (2*A-1)+(2*B+h-2)+h = 2*31-3 = 59 positions.
The center is the h=1 instance. No left feasibility assumption
goes untested or depends on the actual tournament.

Adding r in-leaves at p increases the left lane by 2r. They can be
placed at the end of the incoming singleton queue. This transfers each
direct certificate to host 2(31+r)-3 without changing its right lane
or median core.

## Adaptive literal certificates

For every remaining branch-word forest, exhaust the median patterns
for the chosen width, with an independently checked median-score
dynamic program. Find a common fixed split L+h+R=59. For each model
inject a connected subtree containing p into distinct core positions,
checking its arcs and recording its off-core components. For each
component the verifier recalculates the actual number c of compatible
central vertices on its side at the relevant attachment. The available
neighbors before subtracting previously used exterior vertices are at
least floor((W+d+1)/2)-c. If the ordered prefix through a job of order
s has P vertices then P<=floor((W+d+1)/2)-c-u+s is an exact valid
deadline. Check these integer inequalities separately in each model.

For stable lift, the adaptive core contains p and at most seven other
vertices (width at most eight). Hence at least eight of the 15
in-leaves of p remain outside the core. Append r identical-deadline jobs
immediately after the last such old singleton in the sorted left
queue, and increase L by 2r. Every old deadline increases by r, while the
prefix increases by at most r. Every new prefix is at most the old
prefix at its insertion point plus r. The right side and the set of
median core models are unchanged. Thus this verifies the same
qualifying strict reversal classes for every n>=31, not at n=30 or n=29.

Never interpret these certificates as a proof of the full e0 family
or unrestricted Sumner conjecture. They do not claim end-to-end Lean
verification or historical priority.
