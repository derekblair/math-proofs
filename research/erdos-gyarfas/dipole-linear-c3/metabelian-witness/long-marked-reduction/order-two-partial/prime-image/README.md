# Prime displacement images in the order-two marking

The order-two marked quotient has a simple dyadic cycle whenever the
odd fiber F has prime displacement-image size |(T−I)F|. The previously
proved identity case additionally covers image size one. The result
lifts to a finite abelian fiber with this image size on its odd shadow.
These are subfamilies of the order-two case, not its full proof.

Write J=im(N), N=T−I, and let e generate J=C_p. The additive automorphism
T acts by a scalar λ on J. If λ=−1 then N²=−2N, hence T²=I
globally; the [signed slit and commuting proofs](../SLIT.md) apply.
The case p=3 and λ=1 is the [separate rank-three proof](../image-three/README.md).

## Images of size five and seven

Retain one bridge as identity, and write a,b for the two local shifts.
Simplicity gives a,b∉J. If the two local maps are noncommuting, write
Na=i e and Nb=j e with i≠j. Rescaling e allows exactly (0,1) and
(1,j), j≠1. This exhausts the possible ordered data on each slit.

A start x with N x=k e exists for every k. For any integer m,
put S_m=m modulo p if λ=1, and S_m=(λ^m−1)/(λ−1) otherwise.
Then T^m x=x+S_m k e, and T^m a or b is obtained with i or j.
This follows by induction in both directions from the action on J.
Each prefix's difference from x is therefore an explicit
integer linear form in a,b,e. The checker reconstructs every prefix by
signed suffix powers. It uses a canonical lift of the e-coordinate
modulo p: choose each successive change to be 0,1,…,p−1. This does
not change the represented value because p e=0.

The proof starts with p e=0. Each internal tape closes from its chosen
k by a checked relation. If any prefix repeated, the equality of its
a,b,e row with another prefix's row gives a verified strict child
lattice (shores and rows must agree). Impossibility leaves either
annihilate e, imply a or b belongs to J, or have a vanishing row with
nonzero N-image. The exact image of a row (u,v,w) under N is
(ui+vj+(λ−1)w)e. Membership saturates only at powers of two, sound on
all odd F, not just the p-primary part. The independent replayer checks
all 50 charts, 4,510 nodes. If noncommuting comparisons on both choices
of bridge are ruled out, the [commuting comparison proof](../COMMUTING.md)
finishes the graph.

## Prime images at least eleven

If λ=1, the three displacement images for r=1,2,3 have size p.
If λ has order ≥4 they again all have size p. The generic
[slit union bound](../SLIT.md), its signed exceptions, and the commuting
case together suffice. It remains to handle λ of order 3.
Here N restricted to J is invertible, so F is the direct sum of J
and K=ker(N): given b choose its J component using N|J, leaving
kernel component. On K, T is identity. Both local shifts a_K,b_K
are nonzero there by simplicity. If their J components are equal
then the maps commute; otherwise translate the J origin and scale its
generator so the two J shifts are 0 and 1. Only noncommuting slits
need to be handled.

Use the generic C32 tape in SLIT.md. Its pure differences cannot
vanish because T²−I and T²+I on the nonzero J-difference have
nonzero scalars. Of the four possible gap-3 equations, the first
three have nonzero J components −λ,1,λ² under the normalized
shifts (the literal coefficients are computed by the generic
profile checker). The fourth right side is −(T²+T+I)b, equal
to −3 b_K. If either K-shift has order other than 3, swap shores and
rows together if necessary so that b_K is that shift up to sign;
this preserves the retained-bridge layout and replaces λ by its
inverse. Consequently every gap-3 equation is impossible. The
generic projected profiles then leave at most eight gap-1/gap-2
cosets, each of weight 1/p, so a simple C32 exists.

If both K-shifts have order three, their span is C3² or C3 with
the two relative signs. Work on this invariant small K-subgroup
together with J. Evaluate the literal 32-word
01012012012012102012102102102012 with the J coordinate in
the cyclotomic integer ring Z[ζ], ζ²+ζ+1=0, and the K
coordinates in C3 or C3². From root zero it returns to zero.
Every pair with equal base and K positions has a J difference
of nonzero norm from {1,3,4,7}, independently checked for all
three K possibilities. Specializing ζ to λ preserves nonzero
differences for p≥11 (a zero residue would force its norm divisible
by p). This gives C32 after specialization. Thus every prime
image size is handled, without asserting closure for composite
images.

Replay: `python3 verify_cyclotomic.py` and `sh replay.sh`.
The exact data and written graph argument are not end-to-end Lean.
