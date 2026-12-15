# Order two: all large displacement images

Consider the order-two marked Schreier case on a finite odd abelian
fiber F. The two local linear parts are the same automorphism T; the
two row switches have commuting linear parts relative to T. Write
J_r=im(T^r−I), a_r=|J_r|, and J=J_1. Then the dyadic conclusion holds
whenever a_1≥27. It also holds whenever T³=I, without a size assumption.
Together with the proved all-prime and trivial cases, this reduces the
odd displacement-image search to sizes 9, 15 and 21 (size 25 is also
covered below). Those sizes are settled independently in the
[composite spectral proof](../composite-spectral/PROOF.md), with a
second [size-nine exact atlas](../image-nine/README.md). For finite F
apply to its odd shadow and lift through the characteristic 2-primary
subgroup; this appendix by itself only handles the stated subfamilies.

Assume for contradiction that there are no dyadic cycles. Compare the
two within-row maps A(x)=Tx+a and B(x)=Tx+b in the gauge of one retained
bridge. In either bridge gauge a,b are nonzero modulo J because a
repeated local mark is fixed-point-free. Write d=b−a. We may assume
T²≠I, since the signed cases of [SLIT.md](../SLIT.md) and the
[commuting proof](../COMMUTING.md) close that case. A commuting
comparison forces A=B under no dyadic cycles: that earlier proof gives
equality or inverse globally when both have common part T, and the
inverse would imply T²=I.

Thus we only have to account for a noncommuting comparison, Td≠d.
By the signed C16 results we can assume T²d≠±d. In the exact universal
C32 slit tape of SLIT.md the pure clashes are then impossible.
The permitted maximal mixed clash profiles (gap 1,2,3) are
(0,0,4),(1,1,2),(5,3,1); each attained right side for gap r forbids a
single coset, proportion 1/a_r. We use not merely the count but the
exact gap-2 and gap-3 right sides from that same independently checked
literal tape. Write Z₃=I+T+T². The polynomial identity
`Z₃ - T(T+I) = I` gives J₂+J₃=J and a₁≤a₂ a₃.
All three cardinalities are odd.

## a₃≥5

If a₂≥5, every mixed weight is strictly below one; the largest needed
calculation is 5/27+3/5+1/5<1. If a₂=1, T²=I was disposed of.
For a₂=3, all patterns except the three possible term group
corresponding to a+b=0 modulo J have weight less than one. Indeed
if that group is absent then there is at most one gap-2 right side,
and the three bounding profiles with this restriction have weights
at most 4/5, 1/27+1/3+2/5, and 5/27+1/3+1/5.
Thus some member of the group must lie in J₂. Exact Laurent reduction
modulo T²−I shows all three are congruent to −Ta−b modulo J₂.
Consequently, on F/J₂ the two projected local permutations are
inverses (T is an involution there). Applying the same argument in
the other bridge gauge, each pair is equal or inverse on the odd
quotient. This quotient graph is proper: J₂⊆J and local fixed points
would imply a∈J or b∈J; the vertical steps always change row.

Use the independent-powers argument from COMMUTING.md in the quotient:
the repeated local permutation A is transitive on each fiber because
the derived action is, and the switch normalizes its cyclic group.
If both comparisons are equality the derived action is trivial,
contradicting the proper quotient. Otherwise T is an involution
whose order divides the odd order of A, so T is identity on F/J₂.
This would give J=J₂, contradicting a₁≥27 and a₂=3.

## a₃=3

Then a₂≥9 by a₁≤a₂a₃. The two mixed profiles with gap-3 count≤2
have weight strictly below one (verified rational inequalities).
Only profile (0,0,4) can cover; it needs at least three distinct
attained right sides in J₃. Their conditions modulo J, counting
the double occurrence, are
    2a+b=0;  a+2b=0 (twice);  3b=0.
For any three of these to hold implies a=b and 3b=0 modulo J:
the duplicated condition and at least one of the other two are
necessary. Thus d belongs to J. On F/J₃, T³=I and Z₃ d=0,
so the same four Laurent right sides evaluate, in some order, to
    −Z₃ a + {−Td, d, T²d, 0}.
If d is nonzero on F/J₃, no element appears three times in the
braced list. In an odd group with T³=I, −Td is different from
both d and T²d unless d=0, and all three nonzero entries differ
from zero. At most the two entries d,T²d may coincide. The need
for at least three zero right sides on that quotient therefore
forces d=0 there. Both bridge gauges give projected equality
(noncommuting by this argument, commuting already equal globally).
But then the two marks commute on the entire odd quotient: x is
(A,A), and the other switched comparison says V commutes with A.
Its derived action is trivial, contradicting transitivity and
properness, exactly as above.

## a₃=1: T³=I

This case works for all odd a₁≥9; smaller cases have already been
handled (identity or primes). The map T+I is invertible since
(T+I)(T²−T+I)=2I, so a₂=a₁. The generic slit tape's gap-1 and gap-2
cosets number at most eight by the displayed profiles.
A gap-3 comparison is now independent of the start and would
need its whole right side to vanish. Applying N=T−I to the
first three right sides gives −TNd, Nd, T²Nd, respectively,
in some order: Z₃N=0 and the checker gives their residues modulo
Z₃. Each is nonzero since Td≠d. The fourth right side is −Z₃b.
Thus under no dyadic cycle we must have Z₃b=0. Swap shores and
rows together to interchange a and b up to inverse factors.
This preserves the retained slit and replaces T by T⁻¹, so
also Z₃a=0. In particular a and b are nonzero of order three in F/J.

Now use the literal slit tape `01012012012012102012102102102012`.
Its total exponent is three, and both lamp polynomials of its
endpoint are zero in Z[t,t⁻¹]/(t²+t+1); hence it returns exactly.
At equal shore, row and exponent modulo three, all compared
differences are shifts or signs of d, 2d, or (T−I)d (computed
in the same cyclotomic ring). They are all nonzero. For gaps
one and two, normalize to the single equation N x=u: on J the
inverse of T+I is −T. There are 14 exact candidate right sides
before projecting to F/J. The nonzero order-three pair a,b is
independent, equal, or opposite on that quotient. The numbers
of right sides that can belong to J in these three cases are
respectively 0,0,4, by the exact displayed-word replay. Thus
at most four cosets forbid start points, insufficient to cover
J of size at least nine. The resulting cycle contradicts the
assumption on the slit. Both slit comparisons must commute,
so the earlier commuting argument finishes.

## The size-25 image

Also suppose |J|=25. The possible groups J are C25 and C5².
Let Q be the restriction of T to J. If J=C25 then Q is scalar
and `X²+X+1` has no root modulo 5, so Z₃ is invertible on J.
If J=C5² the same quadratic is irreducible over F5. Either its
polynomial in Q is invertible (minimal polynomial coprime to it)
or the quadratic is Q's minimal polynomial, in which case
Z₃ kills J and T³=I on F. That case is already finished above.
So a₃=25 in the remaining cases. The image size a₂ is 1,5,25;
a₂=1 is the involution case. For a₂≥5 all the three mixed profiles
are strictly below one; in particular the largest relevant check
is 5/25+3/5+1/25=21/25. Thus size 25 is closed as well.

Run `python3 verify_large.py` here with the adjacent slit checker
available. The exact coefficient calculations include the Laurent
reductions, profile proof, pure-unit checks and rational bounds;
the group and graph transfer is the written argument. This is
not an end-to-end Lean proof.
