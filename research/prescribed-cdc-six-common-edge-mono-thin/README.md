# Six marks, a common edge with two (1,5) endpoints and thin outside profiles

Conditional on the certified robust five-mark relative theorem and its
exact rooted thin catalogue. Consider a six-mark tree whose common
Steiner intersection is one edge, where the exterior arms at each
endpoint partition the labels into sizes one and five. Assume both
five-support exterior profiles are thin. They cannot contain a pure
pair period in a robust no-flow tree (merge that pair and use the
relative theorem), so each is covered by this exact catalogue. This
packet does not cover either rich exterior arm, other endpoint support
patterns, or a larger common core.

Let x and y be the singleton labels at the two endpoints. Contraction
of a monochromatic outside arm to one leaf preserves its unique stem
load and cost pair. The labels x and y are distinct: otherwise both
mono-arm stems together separate their label from every other mark
with a cut of size two.

Let G be the normalized outside profile omitting x and H that omitting
y. With the common-edge stem normalized to A, the two rooted graft
profiles are T_x G union tau T_x G and T_y H union tau T_y H, where
T_i(p,v)=(v+e_i,p+e_i). Simultaneously swapping both palette choices
lets us test just the same- and different-mono-color relative cases.
Applying the involution T_x gives respectively:
- G matches H shifted in both coordinates by e_x+e_y.
- G matches (q+w+e_x,w+e_x+e_y) for a point (q,w) of H.

Since G omits x and H omits y, the first case demands scalar point
(p,v)=(1,1) at y in G and x in H. The four common loads then match
literally. The second demands (0,1) at these respective labels, and
matches the common loads after the indicated shear. In either case
only three of four common loads are independent by fixed stem parity.
EdgeMono.lean checks the identities and both private restrictions;
the Python control builds actual physical lifts in all six coordinates.

The private cut at the opposite singleton must have both clipped
pair costs at least three after grafting the absent sibling, since
the other endpoint supplies (1,1). The catalogue leaves 39,333
oriented profiles under this gate, in 2,170 S4 orbits fixing the private
mark. The exact same/different tests are symmetric under arm exchange
(the shear is an involution) and equivariant for common-label
permutation. Quotient the first arm by S4 and test every relative second
orientation, using a triangular loop for arm exchange. The certified
raw count is 40,512,602, of which only 27 miss both relative color
matches. The C++ checker records the first failed cut for each.
The Python audit confirms both full physical color disjointness and
failure of the actual paired cut test on all 27 literal records.
A failed conservative paired upper bound cannot reject any true cut.

Run `bash replay.sh` with adjacent five-mark certificate sources or
pass their exact five-mark rooted catalogue. Requires C++20, Python 3,
and Lean 4.27.0. The small algebra is verified in ordinary Lean; the
large profile enumeration is exact C++, not an end-to-end Lean proof.
