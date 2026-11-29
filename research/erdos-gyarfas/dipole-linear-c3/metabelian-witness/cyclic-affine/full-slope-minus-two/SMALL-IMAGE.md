# Small odd displacement images for slope −2

Consider the proper affine strip with two shores and left-to-right
level shifts (0,1,−2), fiber maps (I,I,P_e) where P_e(b)=Tb+f_e,
and T an automorphism of an abelian group M. Assume integer levels
or a wrapped marked period greater than nine. Let D=(T−I)M and
a_2=|(T+I)D|. This supplement proves a simple C8, C16 or C32
for the numerical cases |D|=a_2=3,5,7 (assuming no two-primary torsion
for the ternary case); by swapping the first two labels and negating
levels the same applies to slope 3. It does not address a_2=1.

Use the supplied 1,199-node exact Laurent collision chart. A selected
tape closes at every b: its actual level displacement and signed
third-color exponent are zero, and the Laurent endpoint translation
belongs to the node's exact integer relation lattice. Every possible
same-exponent repeat yields a strict child, adding its relation and
checked T-shifts. Assume none of those repeats. The mixed equations
then ask B=u or (T+I)B=u with B=(T−I)b. These each exclude at most
one coordinate B in D, because T+I induces a bijection of this D.
If no valid b remains, one may choose exactly p=|D| distinct formal
events whose B coordinates cover D. In particular each selected u
lies in D. The checker considers every possible selected p-subset.

Project H and those u onto M/D, where T=1. The independent evaluator
enumerates simple base cycles of length 8 or 16, with exponent ±1,
whose same-shore spans are at most nine. Their projected return lamp
is a finite integer combination of f_e. The checker tests every
translation of each such lamp supported by the relevant augmented
lattice. If the return lamp is forced zero modulo D (or its power-of-2
multiple is, on M/D with no 2-torsion), the actual return displacement
lies in D. Both (T−I)M and (T^(−1)−I)M are D, so the affine return
has a fixed point. That gives a simple lift because the projected
base cycle is already simple. The rational triangular computation of
the order of a vector in a quotient of an exact HNF lattice uses the
lcm of denominators, not rational membership.

In the exactly eight exceptional selected triples at nodes 1 and 225,
p=3, the projection still forces f_3,f_5,f_6 into D. In this case
D=C3 and T restricts to I on D (its other automorphism would make
a_2=1). All selected events use gap 1 and have support among these
lamps; identifying D with Z/3, their three evaluated RHS must be
distinct. Exactly 12 assignments of (f_3,f_5,f_6) satisfy at least
one residual triple's required distinctness. The checker validates
each using one of three literal C16 tapes, starting in level 1.
Keep affine edges only from levels 3,5,6 and choose a coset b+D with
(T−I)b=u, possible for every u∈D. On that coset all retained third
edges act as additions by f_e+u; the other two colors preserve the
fiber value exactly. Eight assignments have a tape at u=0 and four
need a nonzero choice. This checks simple cycles in an actual
subgraph, not projection of a finite model's cycles without a lift
argument. All these tapes also obey the same-level span bound.

For finite odd M, the cases |D|∈{3,5,7} and a_2>1 are precisely
these numerical cases. Geometry of levels and prior high-image results
are separate from the exact small-image checker. Neither the general
slope theorem nor an end-to-end Lean proof is claimed.
