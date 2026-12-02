# Exact-four shortest longest-route exclusion through L=25

Let H be a connected simple dyadic-free two-pole of order at most
half that of a minimum-order Erdős–Gyárfás counterexample. Suppose
its actual simple terminal path-length spectrum S has exactly
four elements. The [preceding structural proof](../erdos-gyarfas-exact-four-structure/PROOF.md) and
[progression exclusion](../erdos-gyarfas-no-four-term-progression/AP_PROOF.md) show H is
biconnected, its marked ports are nonadjacent, S is not an AP,
H minus its two portals is connected, and at most one component
off a longest portal path can have just two distinct contacts.
This note applies the stronger local cover to all such spectra
whose longest actual terminal path has L≤25 edges, regardless
of the order of H. It does not assume an order bound for H.

As before, S has a hit in D, a hit in S+1, and mixed two-copy
hit in 2S+1; D={4,8,16,…}. Here 2S is the Minkowski sum,
not a dilation. Both parities follow. Filter all four-element
subsets of [2,25] under these conditions and the general
parity-dependent route cap. There are 898 spectra, nine of
which are already excluded progression profiles.

## Two edge gaps for the remaining 889 spectra

Fix a longest path P=0,…,L, and Δ={L−x:x∈S}, including zero.
Choose one actual strict power ear per outside component and
retain all actual chords. Distinct selected items (chords or
different outside components) have disjoint internal vertices.
Any three chosen intervals with pairwise disjoint interiors
have independent replacements (touching endpoints are allowed).
If the three positive deficits are not all equal, choose two
unequal deficits and then add the remaining one: at least five
distinct terminal lengths result. If all equal, one gets the
excluded four-term AP. Thus the ear/chord intervals can all
be stabbed by two **edge gaps**, greedily choosing the last
gap before the smallest right endpoint. One gap is allowed
twice.

The independent support filter in support2.cpp uses only
one component at a time. An outside component with up to four
distinct contacts contributes a chosen power pair; to test
support for a given contact, we may forget every other contact
apart from that pair and the contact under test. This leaves
a legitimate connector on two or three contacts, using its
tree distances. Chords use exact pair spans. The filter
enumerates every spacing/deficit pattern on two or three
contacts, checking the local ear plus route-arc cycle,
nonnegative tree distances, all triangle inequalities and
tree parity. It grants support to every participant at
all gap positions lying in a possible selected strict
power interval (or chord interval); all relative patterns
are translated through every allowable position. For
each candidate pair of gaps the bitwise union of their
supports must cover all P vertices. This is necessary, not
sufficient, and does not limit later representative trees
to three contacts. Reflection of P permits testing just
one symmetry half for the first ordered gap. Exactly
787 profiles pass this weak support test.

## Exact weighted cover on the 787 relaxed candidates

The exact weighted-enumeration construction from the AP
packet applies to every Q; choose a real power ear first,
keep its exact witnessing attachment neighbors, choose one
inside neighbor for each other contact, and put the internal
ear into a spanning tree before taking the induced minimal
subtree between these selections. Enumerate every weighted
2- or 3-arm star and 4-contact quartet as applicable; the
quartet uses all three splits with a zero stem contracted.
The deficit-rank argument bounds the six deficit entries to
at most four matrices per quartet; the reconstruction
rechecks all six integer distances. One representative
might qualify by more than one power interval, so its
allowed gap-pair mask is the union over its possible
power intervals. While adding items, intersect their
gap-pair masks to enforce one shared pair throughout.
Chords have one allowable interval. Every true candidate
has a representative weighted cover with this property.

There is at most one outside component with just two
distinct contacts. If it exists and has attachment span d,
its full set of actual replacement deficits is exactly Δ by
saturation, so it must admit all ear lengths d−δ with
δ∈Δ. All are at least two and the associated arc cycles
2d−δ must avoid D. We retain one representative power ear
in its compressed graph, but when testing compatibility
against another item we can test every ear alternative
from this saturated pair: each occurs literally in H and
is independent of the other item's interior vertices. No
alternatives are used simultaneously from the same Q.
A two-contact component with contacts at both actual
portals would disconnect H when those portals are removed
(the longest route has interior vertices outside Q), so is
also forbidden.

The exact-cover routine checks every allowable item at an
uncovered route vertex, requires coverage at all vertices
and preserves the single available nonbackbone incidence
at each original degree-two portal. Monotone checks reject
forbidden actual terminal lengths or dyadic cycles in the
retained weighted skeleton, and exact two-item geometry
gives additional safe pairwise checks. Memoization records
selected item sets (both weighted graph and surviving
gap masks are determined by the set). Retaining only a
spanning-tree representative of a component cannot
introduce any cycle or path of H; every reported violation
expands to a literal simple path/cycle in H. The search
never needs to require all lengths of S to appear in this
reduced skeleton, a deliberate relaxation.

This proves that every exact-four half-size pole must have
**L≥26**. The finite check is route/spine-based, not an
enumeration of graphs of order at most 25, and does not
settle the remaining longest routes or the full conjecture.
