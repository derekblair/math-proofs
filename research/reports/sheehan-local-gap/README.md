# A two-edge 2-factor switch with a sharp linear Hamiltonian radius

For every m≥6, there is a simple bipartite 4-regular graph on 4m
vertices and a designated Hamilton cycle C with these properties:

| Alternative to C | Minimum number of replaced edges |
| --- | --- |
| A different spanning 2-factor | 2 |
| A different Hamilton cycle | floor((m−1)/2) |

For m≥8 the closest different 2-factor is unique and has two
components. The exact number of closest Hamilton alternatives is
2k for even m and 2·(k²+1+[k odd]) for odd m, where
k=floor((m−1)/2). The host has a two-edge cut. The result does not
claim the same constant-versus-linear gap at higher connectivity.
It shows why finding an inexpensive second 2-factor can be far
from finding a nearby second Hamilton cycle.

## Two copies of a modified port block

Start with the bipartite circulant in the [switch-radius
report](../sheehan-bicirc-switch-radius/README.md). Its left
vertices L_i are adjacent to R_(i+d) for offsets d∈{−1,0,1,2},
and its reference cycle C₀ uses −1 and 0. Delete the blue edges
L₀R₂ and L_(−1)R₀, and add L_(−1)R₂ (offset 3). Call this block B.
The edge e=L₀R₀ is still present. Exactly its endpoints now have
degree three; every other vertex has degree four. The added
edge is distinct and all four base shifts are different for m≥6.

Use two copies B₁,B₂ of B. The only edges between the copies are
L₀¹R₀² and L₀²R₀¹, which complete the host to a simple 4-regular
graph. Its designated cycle follows C₀−e in each copy and uses
both of these seams. Replacing the two seams with the two e
edges leaves the two separate C₀ cycles, a different 2-factor.
Any single-edge replacement preserving every degree would
replace an edge by another edge with the same endpoints,
impossible in a simple graph.

## Reduction to one fixed-edge block

Every global Hamilton cycle uses both seams, since every
spanning cycle must cross the two-edge cut a positive even
number of times. In each copy it follows a spanning path
between the endpoints of e. Adding e closes such a path
to a Hamilton cycle of B containing e; conversely deleting
e gives the path. This is a bijection, and the global
replacement cost is the sum of costs relative to C₀ in
the two blocks. It suffices to find the least positive
distance for a Hamilton cycle of B that contains e.

Any nontrivial difference against C₀ still has positive
alternating advance: its blue shifts are 1,2 and the one
exceptional 3, and its deleted red shifts are −1 and 0.
For k replacements and winding w≥1 the total advance
m·w is at most 3k+1. If w≥2 this is already sufficient
for the claimed lower bound.

For w=1 the difference has one alternating circuit. The
cut order on C₀ agrees with the successive left indices;
its gap-path reconnection depends only on whether the
removed red shift at each cut is −1 or 0. The
[same four-case table](../sheehan-bicirc-switch-radius/README.md#one-winding-component-count)
therefore applies despite the longer blue step. In particular
the Hamilton condition permits at most one −1 deletion.
The sum of the blue shifts is at most 2k+1, so
m≤2k+2. This gives k≥floor((m−1)/2).

## Attainment and multiplicity

All of the following patterns have winding one and a
simple alternating circuit because their advances are
strictly positive and sum to m. Right endpoints lie in
the disjoint forward intervals of their respective advances,
so the replacement is a degree-preserving exchange.
At the minimum k, winding ≥2 is impossible because 3k+1<2m.

- **Even m=2h.** Here k=h−1. Equality m=2k+2 forces
  one deleted red −1 edge, the single blue 3 edge, and
  blue 2 at every other position. Root at L_(−1),
  the origin of the blue 3 edge. Its first advance
  skips L₀, so the reference edge e is retained and
  the forbidden blue 2 out of L₀ is unused. The
  forbidden blue 1 out of L_(−1) is also unused.
  There are exactly k positions for the unique
  negative red cut, and every one is connected by
  the gap-path criterion. The rooted sequences
  produce distinct edge sets.

- **Odd m=2h+1.** Here k=h. Let s be the indicator of
  using blue 3, t the indicator of one red −1 cut,
  and u the number of blue 1 choices. The winding
  identity is s+t−u=1, giving exactly these patterns.
  (i) With (s,t,u)=(0,1,0), root at the unique
  negative cut. All blues are 2 and the only exclusion
  is that L₀ cannot be one of the changed left vertices.
  There are m rotations, exactly k of which hit L₀,
  so there are m−k=k+1 choices. (ii) With (1,0,0),
  root at the exceptional blue 3 edge; the all-zero
  cuts give a connected tour exactly when k is odd.
  (iii) With (1,1,1), choose any of k positions for
  the negative cut and any of the k−1 non-root
  positions for the blue 1. As in the even case the
  first advance skips L₀ and all forbidden edges
  are avoided. Thus the total is k²+1+[k odd].

At global distance k, exactly one copy changes, because
each distinct block path costs at least k and k>0.
This doubles the exact block multiplicities.

## Uniqueness of the disconnected nearest factor

A spanning 2-factor crosses the two-edge cut in either zero
or two edges. With zero seams and replacement cost two, both
deleted seams require their deficits to be repaired by the only
two available edges joining the four deficits within their
copies, the two e edges. With both seams, one edge replacement in
one copy cannot preserve degrees, so both replacements
would have to be in the same copy. If its new edges do not
include e, add e to restore local degree two, even if the
result is disconnected. The positive winding inequality
m≤3k+1 still applies, which excludes k=2 for m≥8.
If the new edges include e, the deleted edges must be
L₀R_(−1) and L₁R₀ to clear the deficits at the two ports.
This would require the second new edge L₁R_(−1);
offset −2 is not allowed at L₁ for m≥6. Thus neither
case yields a distance-two factor with both seams, and
the split into the two C₀ cycles is the unique closest
different 2-factor for m≥8.

## Verification

Run `bash /path/to/sheehan-local-gap/verify.sh` from the
configured Lean project. The graph and winding arguments
are written, and Lean verifies the exact winding bounds,
odd/even budgets, product minimum, and single-edge degree
obstruction. Independent Python literally enumerates the
modified block and counts all Hamilton cycles retaining e
for m=6..13, including their closest multiplicities. It
also checks the global degree-four construction, a cost-two
disconnected factor, and tight Hamilton constructions for
m=6..1024, and all distance-two global exchanges for m≤42.
For background on the switch reconfiguration notion see
[Takaoka (2018)](https://www.mdpi.com/1999-4893/11/9/140).
This is an exact local-search separation, not a proof or
counterexample to Sheehan, and no priority claim is made.
