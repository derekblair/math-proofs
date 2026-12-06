# Three-row twist-free strip: exact dyadic-cycle certificate

Any abelian-voltage lift of the following finite colored base patch
contains a simple C16 or C32. The base has two shores; on each shore
coordinates are 0<=e<=5, 0<=r<=2. The three left-to-right edge types are
(e,r)->(e,r), (e,r)->(e+1,r), and (e,r)->(e,r+1) whenever the endpoint
stays in the patch. The first two have identity fiber maps, and the
third adds an arbitrary abelian fiber displacement f_(e,r). In
particular there is no torsion wrap between rows 2 and 0.

The chart begins at the zero integer relation lattice on the twelve
formal displacements f_(e,r), 0<=e<=5, r=0,1. At each node the
specified tape has exact shore/row/level closure and its additive
endpoint belongs to the node lattice, so it closes in the actual lift.
For each possible same-coordinate repeated prefix the checker
obtains its literal integral difference and verifies the specified
strict child, adding that actual equality. If no equality occurs,
the tape is a simple cycle. Otherwise choose a child. Strict
inclusion and a finite checked set of reachable lattices ensure
termination. The independent dense HNF checker reconstructs every
prefix directly by counting earlier oriented steps and checks all
264 nodes (184 C16, 80 C32), with maximum same-shore e-span four.

## Consequence for nonregular metabelian coset actions

Use right labels acting on H\\G where A=G' is abelian. Assume the
marked abelian quotient G/(HA) has a presentation as a quotient of
Q=Z×C3 with x the image of (1,0), y the image of (0,1), and the
torsion axis injective. Let n be the order of x modulo that torsion
axis, possibly infinite. If n>4, the proper dipole graph contains a
simple C16 or C32. In the finite cyclic C_N case, n=N/3, so N>=15
suffices in this marked family.

For each abstract coordinate use H b y^r x^e with b ranging through
M=A/(H∩A). This indexes one outer fiber: HA is normal, and two such
representatives for given (e,r) are equal precisely when their b
classes coincide. Color 0 keeps the representative. Right x moves
to (e+1,r) with b unchanged. For r=0 or 1 the y edge moves to
(e,r+1) and changes b by the class of

    y^r x^e y x^(−e) y^(−r−1),

which lies in A since its abelianization is zero. No y wrap edge is
used. Thus the lift of this patch has exactly the preceding additive
model, with no assumption on the linear action of y³ or H. If n=5
the patch may identify some of its outer fibers under mapping to the
actual graph; this is harmless: in any individual tape, same-shore
different e levels differ by at most four. Equal images in G/(HA)
force e difference a multiple of n, hence equal e, and then equal r
by torsion-axis injectivity. Its actual repeat tests are exactly those
already in the chart. Same level but different shores remain distinct.
No finite-fiber hypothesis or regular action assumption is required.

Run **bash replay.sh**, with Python 3 and SymPy. This is an exact
integer certificate with a written lift, not end-to-end Lean. The
two-row d=2 model, short marked periods n<=4, and the unrestricted
Erdős–Gyárfás conjecture are not claimed.
