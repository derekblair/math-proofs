# Exact small-image closure for the slope-two affine strip

Let M be an abelian group and T an automorphism. The proper bipartite
strip has levels in the integers, two shores, and three left-to-right
matchings with level steps 0,1,2 and fiber maps I,I,P_e. Here
P_e(b)=Tb+f_e is applied at left level e. We also allow cyclic levels
whose displayed lifts agree with this strip and whose period is >7
(the exact same-shore span of every word in the supplied chart).

Write D=(T-I)M, a1=|D|, and a2=|(T+I)D|. The checker verifies the
five numerical cases (a1,a2)=(3,3),(5,5),(7,7),(9,3),(9,9).
It proves existence of a simple C4, C16 or C32. Odd-order M is a
sufficient ambient hypothesis; for a1=5,7,9 every audited augmentation witness
has coefficient one, so no oddness is needed for those numerical cases.

## Coverage threshold and exact failure branches

For the 1,324-node chart, first use the usual pure collision argument.
A tape has zero level/shore displacement and zero signed exponent and
its endpoint lamp relation lies in the node's exact integer lattice H.
It closes at every b. A same-level, same-shore collision with equal
signed exponents is independent of b; its raw coefficient vector
together with finitely many T-shifts is the exact strict child. The
checker reconstructs all these comparisons using suffix powers. Thus
one may assume no equal-exponent collision remains at the node.

Write a variable prefix as T^s b + w, and normalize mixed-exponent
comparisons by multiplying with T^(−t) where t is the smaller exponent.
Then they ask (T^r−I)b=u for r=1 or 2, with an explicit right hand
side u. Using B=(T−I)b this is B=u or (T+I)B=u respectively. Thus in
the finite group D each nonempty gap-1 constraint covers one B, and
each nonempty gap-2 covers a1/a2. Duplicate *formal* equations may
be merged on extraction; accidental further coincidences only reduce
coverage. If a simple cycle does not exist, the nonempty events cover
all D. In particular some inclusion-minimal weighted-threshold subset
of these nonempty events has total weight at least a1. The checker
tests **every** such subset of the formal pool. It may test extra ones;
no choice of an alleged cover need be that minimal subset uniquely.

Every selected u belongs to D (for either gap). Project onto M/D,
where T=I. Augment the projected lattice H with each selected u.
This system must still evaluate to zero in M/D. If it entails that
f_e (or a power of 2 times f_e on odd M/D) is zero, then f_e∈D.
Consequently there is b with (T−I)b=−f_e, so P_e(b)=b. The projected
base square 2101 closes at b and has four distinct shore-level
vertices. It gives a simple C4. The integer lattice order computation
is exact (solve triangular Hermite pivot coefficients over Q, then
take the least common multiple of their denominators).

## Eight ternary survivors repaired without branching

The above check leaves exactly eight selected triples when a1=a2=3.
Here D=C3 and T|D=I: its only other automorphism is -I, which would
give a2=1. For N=T−I we therefore have N²=0 and 3N=0. Over the actual
fiber, evaluate all Laurent powers on f_e using T^j f_e=f_e+jNf_e
for every integer j. Add the converted H rows, their N images and
the elementary relations 3N f_e=0. The three selected nonempty
events would have to cover D by three different B coordinates.
A gap-1 normalized RHS gives B=u and a gap-2 one gives B=−u, since
T+I=2 on D. In each of the eight triples the exact converted lattice
identifies two of these coordinates. Thus that triple cannot cover D.

All remaining profiles have a choice of b avoiding their mixed
collisions. For finite odd M these five cases exhaust 3≤a1≤9 and
a2≥3, because a2 divides a1 and both orders are odd. The case a2=1
means T²=I and is **not** covered by this supplement. The general
k=2 theorem, periods at most seven, and the unrestricted conjecture
are not claimed. This is a written proof with a Python exact-HNF
replay, not an end-to-end Lean proof.
