# A noncommuting slit in the order-two marked quotient

Work on a finite abelian fiber F of odd order, in the two-row graph
from [README.md](README.md). Keep one row-switch matching and
gauge it to identity. The within-row nonidentity maps are
A₀(x)=T x+a and A₁(x)=T x+b. Put d=b−a and
a_r=|(T^r−I)F| for r=1,2,3 (here the subscripted a_r counts images;
it is not a translation). Assume the three edges are distinct
and suppose that no simple dyadic cycle exists.

There are two unconditional slit conclusions:
* If T²d=−d≠0, there is a C16.
* If T²d=d but Td≠d, there is a C16.

For the remaining noncommuting case T²d≠±d, there is a C32 if
each of the following is strictly less than one:
    4/a_3
    1/a_1 + 1/a_2 + 2/a_3
    5/a_1 + 3/a_2 + 1/a_3
In particular it suffices for all three images to have at least
11 elements. Either row switch may be the retained one, after
transforming the second local gain by that switch. If the stated
image criterion holds, a dyadic cycle in the proper finite
Schreier cover now follows: otherwise both comparisons must
commute, and [the commuting slit lemma](COMMUTING.md) applies.

## Tape collision proof

Color 2 in these literal tapes traverses only the retained bridge,
either forward from left row zero or backward from right row one.
All tapes close identically as affine maps. The independent suffix
evaluator computes each affine prefix as T^j x + c. For positions
at different projected vertices no equality is possible. At equal
projected vertices, if the exponents agree the collision is a
pure lamp relation, otherwise after dividing by the lower power
it has the form (T^r−I)x=u. Such an equation is empty or one coset
of the kernel, hence excludes fraction 1/a_r. We omit any
same-site segment with only the two within-row colors whose
absolute T exponent is a nonzero power of two. A collision
there would make a within-row permutation have dyadic orbit
period (or a fixed point), already excluded.

For T²d=−d≠0 the tape 2010101201210201 has only nonzero pure
differences d and T d, up to sign. Write J=(T−I)F. Since
(T−I)(T+I)d=−2d, oddness gives d∈J. The class of a in F/J
is nonzero (otherwise A₀ fixes a point). Each possible
gap-1 or gap-2 equation has residue respectively −a or −2a
and cannot hold; both are nonzero in F/J. There is only
one gap-3 equation. T³=I would force T⁶d=d and also
T⁶d=−d, impossible, so its image has size at least three.
Some starting point avoids the one potential coset.

For T²d=d and Td≠d use 2010120121010210.
The pure differences are again d,Td, up to sign. The two
possible gap-1 right sides are −a and −a−(T+I)d;
the first would fix A₀. The two gap-2 sides are
−(T+I)(a+d) and −(T+I)a−Td; the first would fix A₁²
and give a fixed point or C4. The remaining gap-2 side
can lie in its image only when a+b=0 in F/J. The gap-3
side reduces to −(a+2b) modulo J. Those two conditions
cannot both hold since b is nonzero modulo J by simplicity.
Thus at most two equations remain, one per gap, each of
cost at most a third. For gaps 1 and 3 this follows from
Td≠d and T²d=d. If T²=I on all F, the remaining proposed
gap-2 side cannot be zero: its minus part is the nonzero
minus part of d, whereas (T+I)a has no minus part.
If T²≠I then gap 2 also has image size at least three.

In the generic case use 20101012012101021020121021010201.
The ten pure differences are signed shifts of d or
of (T²−I)d or (T²+I)d and are nonzero under the hypotheses.
Reducing the mixed right sides modulo J gives rows in the
formal pair (a,b). Rows implying a=0 or b=0 in the odd
quotient are impossible. For the eight remaining formal
rows with positive multiplicities, enumerate all subsets
of attained rows. If the 2-saturation of their integer
span contains (1,0) or (0,1), that subset is also impossible.
The checker uses exact gcd-of-minors lattice indices to
perform these 256 tiny tests without assuming any order
of a or b. The componentwise maxima of the permitted
bad-coset counts (gap 1,2,3) are (0,0,4),(1,1,2),(5,3,1).
The strict inequalities in the theorem therefore leave
a point outside the union. The two-slit conclusion follows
because an otherwise noncommuting comparison has Td≠d,
and all its three cases have now been accounted for.

Run `python3 verify_slit.py` with Python's standard library.
These are independent literal affine-profile checks and a written
coset proof. The small-image generic-resonance cases stay open;
this is not an end-to-end Lean proof or a full order-two theorem.

## Complete unipotent p-primary branch for p≥5

Suppose F is a finite abelian p-group with p≥5, and the repeated
mark's linear part T has p-power order. The order-two marked
case follows without restrictions on U (beyond UT=TU).
Indeed N=T−I is nilpotent: modulo p, a sufficiently large
p-power of N vanishes by the binomial theorem, and iterating
then maps into p^kF for arbitrarily large k. For r=1,2,3
the factor I+T+⋯+T^(r−1) is rI plus a nilpotent polynomial
in N and is invertible. Thus all image sizes equal |J|.

One may replace 2-saturation in the generic profile test by
saturation at all integers prime to p, since a,b are now tested
in a p-primary quotient. The finite gcd-of-minors replay gives
maximal profiles
* p=5: (1,1,2),(1,3,0),(4,0,1);
* p=7: (0,1,1),(0,3,0),(1,0,2),(4,0,0);
* p≥11: (0,0,2),(0,3,0),(4,0,0).
For the last list all nonzero minors are at most 8 in absolute
value, so testing any one prime ≥11 is identical. If T=I apply
the prior theorem. Otherwise |J|≥p, and the union bound succeeds
except potentially p=5, |J|=5 and profile (4,0,1). At that size
T acts identically on the cyclic 5-group J, so N²=0.

In this critical profile all four gap-1 roots require a=2b
modulo J; the only remaining gap-3 root requires 5b=0 modulo J.
Put e=a−2b∈J and w=N b. A noncommuting comparison has
N d≠0, so w≠0 because Nd=−Nb. Expand T^j=I+jN and write every
forbidden equation in the single coordinate N x. The four gap-1
roots are e+k w, k∈{0,2,3,4}. The gap-3 root would cover the missing
coordinate only if
    (−2e−5b+3w)/3 = e+w,
that is, 5b=0 (since 5e=0 in J). This arithmetic is also replayed.
If 5b≠0 there is an admissible start avoiding all collisions.
Otherwise ⟨b,w⟩ is an invariant copy of F5² (b is nonzero
modulo J) with a=2b+k w for k∈F5. In these coordinates
T(x,y)=(x,y+x), a=(2,k), b=(1,0). Five exact C8 tapes, checked on
this invariant slit, solve all values of k. A noncommuting slit
is therefore impossible under no dyadic cycle. Apply this to each
of the two bridge gauges, then the commuting comparison theorem.
