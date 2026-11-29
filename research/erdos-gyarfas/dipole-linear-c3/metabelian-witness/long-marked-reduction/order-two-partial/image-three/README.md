# The displacement image of order three in the order-two case

In the order-two two-row Schreier model, suppose F is a finite odd
abelian fiber and |im(T−I)|=3 for the common repeated-mark linear
part. Then the graph has a simple power-of-two cycle. In particular
the result applies to arbitrary finite F whose odd shadow has this
displacement size, by the affine 2-primary lift.

Put N=T−I and J=im(N). If T acts on J by −1, then N|J=−2=1 on
this cyclic group, N²=N, and T²−I=2N+N²=0 on F. The signed slit
proof [next door](../SLIT.md) excludes any noncommuting comparison.
Then the two commuting comparisons give the conclusion.

Otherwise T acts trivially on J, N²=0, and T^r=I+rN for all
integer r. Keep a single bridge as the identity and retain
local maps T x+a and T x+b. In a proper graph neither a nor b
belongs to J, since that would give a fixed point. If the local
maps do not commute, N(b−a)≠0. Choose a generator e of J with
N a=i e and N b=j e, where after scaling e the ordered pair
(i,j) is one of (0,1),(1,0),(1,2). This exhausts i≠j.

Use the formal free group of coefficient rows Z³ in a,b,e,
seeded with 3e=0. Any collision yields a relation. Multiplication
by any 2-power is injective on odd F, so a row with a 2-power
multiple in the current lattice is already known to vanish.
The verifier checks this membership by exact integer Hermite
form and the gcd-of-maximal-minors index ratio. It uses only
saturation at 2, never an assumption that F is 3-primary.

At each tape node choose a starting fiber element x satisfying
N x=k e for its specified k∈{0,1,2}; such a root exists since
N maps onto J. All prefixes are x plus a formal row: a local
positive move inserts its lamp with the signed suffix power,
and a negative move inserts minus its T⁻¹ lamp. The linear factor
on x contributes the signed prefix exponent times k e.
Because T^r=I+rN, suffix powers are literal integer affine
expressions. The checker reconstructs them independently of
the search, using no wrap bridge. It verifies the endpoint
relation and every possible coincidence at equal shore and
row. In the absence of a simple cycle an actual coincidence
forces one of the explicit strict child lattices.

Every terminal is either a simple tape or an impossible relation
state. A state is impossible if it forces e=0, implies a or b
is a multiple of e, or has any vanishing relation with nonzero
N-image in J. These tests are exact: N applied to a row with
a,b,e coefficients (u,v,w) equals (ui+vj)e. The three literal
charts have 66, 66 and 80 nodes, first-visit depth at most 3.
Thus a noncommuting comparison yields a C8, C16 or C32 in this
slit. Apply the same argument using the other bridge as the
identity if its comparison is noncommuting; otherwise both
commute and [the commuting lemma](../COMMUTING.md) applies.

Replay: `python3 check_b2_three.py odd` with SymPy's exact HNF
(tested 1.14.0). This solves the stated displacement case, not
all order-two markings or end-to-end Lean.
