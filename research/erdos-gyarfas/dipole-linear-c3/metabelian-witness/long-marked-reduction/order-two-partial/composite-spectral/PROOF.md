# All small composite displacement cases without a finite affine atlas

Use the order-two slit notation: odd abelian fiber F, repeated
linear automorphism T, J=im(T−I), J_r=im(T^r−I), a_r=|J_r|.
The two gauges keep either row switch. Both within-row gains in a
gauge have the same linear part T. This note uses the previously
checked slit tape and large-image argument in the sibling
[slit](../SLIT.md) and [large-image](../large-image/README.md) proofs.

Assume no simple dyadic cycle. The T²=I and T³=I cases are already
settled. In either gauge, a commuting comparison must be equality:
the commuting lemma gives equality or inverse, and an inverse would
imply T²=I. For a noncommuting comparison the signed slit lemmas
exclude T²d=±d, where d=b−a, so the generic tape has no pure clashes.
Its maximal mixed counts (gap 1,2,3) are (0,0,4), (1,1,2), and
(5,3,1), respectively. The possible gaps of exponent 2 contain
the exceptional three-term group with a+b=0 modulo J; if no term
of that group is attained, gap-2 count is at most one. The exact
dominance bounds after removing it, checked below,
are exactly (0,0,4),(1,1,2),(5,0,1).

If one exceptional gap-2 term is attained, then modulo J₂ the two
within-row gains are inverses. Indeed its right side is congruent to
−Ta−b modulo J₂, and T is an involution on F/J₂. If every noncommuting
bridge gauge forces this outcome while commuting gauges are equal,
the independent-powers argument applies on F/J₂. That quotient is
proper (a,b∉J, and J₂⊂J), odd, and derived-transitive, because J₂ is
invariant under the common linear part and the two switches.
Consequently either both comparisons are equality and the derived
action is trivial, or the repeated local permutation A is transitive
of odd order and its involutive linear part is the identity.
The latter implies J₂=J. Whenever we invoke this argument below
the displayed a₂ is strictly less than a₁.

## Spectral order nine (arbitrary odd ambient fiber)

The restriction Q=T|J is a unit on C9, or a matrix on F3².
On C9 the possible image pairs (a₂,a₃) are (1,9),(3,9),(9,3).
On F3² the possible pairs are (1,9),(3,3),(3,9),(9,1),(9,9):
the first three are the minus and split-sign cases, (9,1)
is the single eigenvalue +1 including its Jordan block, and
(9,9) comes from an irreducible quadratic. Indeed over F3,
I+Q vanishes at −1 and I+Q+Q²=(Q−I)². The exact replay
also checks all units and all 48 matrices against this list.
The existing cases T²=I and T³=I apply when a₂=1 or a₃=1.

For (a₂,a₃)=(3,9), if the exceptional group is absent the
exact remaining maximal weights are 4/9, 1/9+1/3+2/9,
and 5/9+0/3+1/9. They are strictly below one. Thus in both
gauges there is either equality or an inverse on F/J₂.
The contradiction from J₂ proper in J applies as above.

For J=C9 and (a₂,a₃)=(9,3), Q is principal modulo 3 and
fixes J₃=3J pointwise. The (0,0,4) profile cannot cover
a noncommuting slit: as in the large-image a₃=3 proof,
at least three attained rows imply d∈J₃ and hence Td=d.
Without the exceptional three gap-2 terms, both remaining
profiles have weight at most 8/9. Without any gap-3 term,
all profiles also have weight at most 8/9. Thus in a
noncommuting slit the exceptional group is attained and
some gap-3 equation is attained. The former gives
b̄=−ā in F/J; with both offsets nonzero there, the only
possible gap-3 augmentation is 3b̄=0 (the other two
classes are 2ā+b̄ and ā+2b̄). Then ā has order three.
The literal retained-slit word 01012012 projects to a
simple C8 on every translated orbit of <ā>, with net
local exponent −1 and offset in J. Since (T⁻¹−I)F=J,
its affine return has a fixed point. The simple projected
cycle therefore lifts to a simple C8, with no need
to restrict the ambient fiber to a 3-group.

For (a₂,a₃)=(9,9), Q is irreducible over F3. The restriction
of T−I to J is invertible, so F=J⊕ker(T−I): given any x
solve N j=N x in J and subtract j. Identify J with F9,
on which Q is multiplication by λ not in F3. For a
noncommuting slit d has nonzero J component. A common
origin shift and rescaling normalize a_J=0,d_J=1,
preserving the K=ker(N) coordinate. For every possible
mixed equation (T^r−I)x=A, its J root is uniquely
(Q^r−I)⁻¹A_J, r=1,2,3, because λ has order four or eight.
The eight potentially attainable augmentation classes
have just 32 compatible subsets, by the original 2-saturated
lattice test on ā,b̄≠0; this does not require the ambient
quotient to be 3-primary. Across these subsets the replay
finds at most seven distinct normalized J roots for order
four and six for order eight. Some root therefore avoids
all possible mixed equations, and the generic word is
simple. No information about the shifts in K is used.

For (a₂,a₃)=(3,3), Q has distinct eigenvalues (+1,−1), with
eigenlines J_+,J_−. Project F onto J_− by composing N=T−I,
the eigenprojection J→J_−, and (N|J_−)⁻¹. This retraction
gives F=J_−⊕F_+, with N²=0 on F_+, im(N|F_+)=J_+; both
components are invariant under the switch linear part U
since UT=TU. On J_− we have T=−1. Under noncommutation
and absence of a dyad, the signed lemma excludes T²d=d.
Since T² acts identically on J_− and T²−I=2N on F_+,
this requires Nd_+≠0. Use Nd_+=1 as the J_+ coordinate
unit and put Na_+=u∈F3. Translate the J_− origin to a_−=0,
and scale it so d_−∈{0,1}. Thus a root's coordinates
(x_−,Nx_+) vary over all nine pairs independently.

For each possible attained augmentation relation
sā+t b̄=0, the term s a_+ + t b_+ belongs to J_+; write its
unknown coordinate h_{s,t}∈F3, common to all rows in that
class. Applying N to the equation requires (s+t)u+t=0.
The replay independently allows arbitrary choices of the
h_{s,t}, even when infeasible jointly. An exact right-side
Laurent row with coefficients k_{i,j} on T^j(a,d)_i then
has minus coordinate

    d_− · Σ_j k_{1,j}(−1)^j

and plus coordinate

    h_{s,t} + Σ_{i,j} j k_{i,j} · (u if i=0 else 1),

using T^j=I+jN on F_+. The left sides for gap r are
((−1)^r−1)x_− and r Nx_+, respectively. The exact maximum
number of occupied root pairs, over all eligible row sets
and all h values, is:

| u | d_−=0 | d_−=1 |
|---:|---:|---:|
| 0 | 3 | 3 |
| 1 | 9 | 7 |
| 2 | 3 | 3 |

Consequently no dyadic forces d_−=0 in every noncommuting
bridge gauge. A commuting gauge gives equality globally
since T²≠I. Now both projected comparisons are equality
on J_−, so the two marks commute on the nonzero
minus-factor quotient, contradicting derived transitivity.
This closes the last order-nine type.

## Spectral orders 15 and 21

J is cyclic, of order 3p for p=5 or 7. The restriction Q=T|J acts
by scalars λ₃∈F₃× and λ_p∈F_p× on its two factors. Since
J₂=(I+Q)J and J₃=(I+Q+Q²)J, their exact possible sizes are:

| a₁ | (a₂,a₃) | reason |
|---|---|---|
| 15 | (1,15) | T²=I |
| 15 | (3,5),(5,15) | exceptional gap-2 group required |
| 15 | (15,5) | direct mixed bound |
| 21 | (1,21) | T²=I |
| 21 | (3,7) | exceptional gap-2 group required |
| 21 | (7,3) | see next paragraph |
| 21 | (7,21),(21,7) | direct mixed bound |
| 21 | (21,1) | T³=I |

For the named exceptional cases the three rounded-up mixed weights
with the exceptional group removed are all <1, so it must be
attained in each noncommuting slit gauge. The conclusion follows
from the F/J₂ argument.

For a₁=21 and (a₂,a₃)=(7,3), if actual counts are dominated by
(0,0,4), a cover of the root space requires at least three attained
gap-3 right sides. As in the large-image proof, the augmentation
conditions force a=b modulo J. On F/J₃ the four sides are a fixed
common term plus (−Td,d,T²d,0); at least three must be zero.
Oddness and T³=I on the quotient force d=0 there, so d∈J₃.
But |J₃|=3, on which T is scalar ±1. If Td=d the gauge is commuting;
otherwise T²d=d≠0, giving the exact signed C16. Therefore a
noncommuting gauge with no dyadic cannot use the (0,0,4) count.
In the other two profiles, if the exceptional gap-2 group is absent,
the weights are at most 1/21+1/7+2/3 and 5/21+1/7+1/3, strictly
below one. Thus again both gauges are inverse or equal on F/J₂
and give the contradiction.

## Spectral order 25

There are two cases. On J=C25 the restriction Q is multiplication
by a unit modulo 25. The polynomial f=X²+X+1 has no root in F₅
(directly check 0,1,2,3,4), so f(Q) is a unit and a₃=25.
On J=F₅², f is irreducible. Either f(Q) is invertible or
the minimal polynomial of Q is f: if f(Q) has nonzero kernel,
a nonzero vector in the kernel has f as its minimal polynomial,
its span under Q is 2-dimensional, and hence it is all of J.
Thus either a₃=25 or a₃=1 (and T³=I on F).

When a₃=25, either a₂=1, giving T²=I on F, or a₂≥5.
The three maximal mixed weights are then bounded by

    4/25,   1/25+1/5+2/25,   5/25+3/5+1/25 = 21/25,

all strictly below one. This closes both order-25 types. No
classification or scan of full affine maps on F is needed.

## Exact replay

Python 3, standard library. Run

    python3 -B check_composite.py ../verify_slit.py
    python3 -B j9_split.py ../verify_slit.py

The replay independently derives the restricted counts by
enumerating compatible augmentation classes, checks the
rational bounds and every scalar on C15/C21/C25, and verifies
the spectral dichotomy directly on all 480 invertible 2×2
matrices over F₅ as a finite control. Order-nine replay verifies
the spectral lists, complete occupancy bounds, and projected C8.
The proof is written
plus exact computation, not Lean.
