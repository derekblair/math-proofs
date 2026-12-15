# Exactly closing the 40-anchor wide strip repair

Write G=Circ(Z/21;±1,±2,±3), H=G strong product C19,
and take I to be the explicit 47-word H strip in
strip47.txt. Start with the independent product
{0,4,8,12,16} × I of size235. Let R contain the strip
anchors in the cyclic y interval starting 11 of
width18. Then |R|=40. Freeze every x copy over the
other seven H anchors, and allow all remaining
vertices to change. **The exact optimum of this
repair is still 235**, with local optimum200. It does
not give an unrestricted upper bound on G² strong
product C19.

The exact unfrozen H support is K, the points with
no closed conflict neighbor in I minus R. It has
277 points. This is exact because every x conflicts
with some point of the maximum independent 5-set
{0,4,8,12,16}; no point in an H fiber conflicting
with a frozen anchor can be added. The remaining
graph is therefore G strong product H[K]. The
original 40 product fibers contribute a valid
200-word local choice. It remains to exclude201.

## Weighted box saturation and coordinate exclusion

Every width-4×2 H box Q is a closed-conflict clique.
A set of independent words in G over this box
projects injectively onto an independent set in G,
so has at most five words. Let n(p) be the integer
number of selected x copies above H point p∈K.
Then n≥0, and all 4×2 box sums load_Q are at most5.
At target201 the total selected count is 201.

FACE-COVERS.in supplies 72 explicit integer box
covers, each with coefficient sum W=40.25D and
each point covered at least D times, where D is
its integer denominator. Each cover satisfies
the exact double-counting identity
```
5W−201D = Σ_Q w_Q(5−load_Q) + Σ_p n(p)(c_p−D).
```
Every term is nonnegative. Hence each w_Q exceeding
the left-hand slack forces load5; each c_p−D
exceeding the left-hand slack forces n(p)=0.
Every cover is independently verified directly
against the literal physical boxes and all 277 points.
Their joint effect is 176 saturation masks and
111 forbidden fibers. Redundant masks are removed
after substituting forbidden zeros, leaving 166
integer variables. All still-possible boxes are
retained as upper inequalities. This deduction
does not assume binarity of the projection.

## Exact projected integer contradiction

Write remaining box inequalities A z≤b (all b=5)
and forced saturation/total equations E z=d,
where z≥0 is the integer multiplicity vector.
All matrices are rebuilt from the literal covers,
not trusted from a solver. PROJECTION-CONSTRAINTS.in
is just an intermediate cross-check.

For any certificate with negative integer multipliers
lambda on inequality rows, free integer multipliers
mu on equality rows, positive denominator D,
and integer target row c, the checker verifies
```
A^T lambda + E^T mu ≤ D c
```
componentwise. Since lambda≤0 and z≥0, this gives
```
D (c·z) ≥ lambda·b + mu·d.
```
Since c·z is integral, round the lower bound upward.
Each new rounded inequality is then available as a
row of A for subsequent exact certificates. Thus the
proof needs only simple verified linear combinations,
integer coefficient comparisons and division with ceiling.

The eleven verified cuts, in order, are (indices are y,time):
```
z(0,0)≤2   z(0,1)≤3   z(0,2)≤2   z(0,3)≤3
z(0,4)≤2   z(0,5)≥2   z(0,5)≤2   z(0,6)≥1
z(0,6)≤1   z(0,10)≤2  z(0,11)≥3
```
The final exact combination has c=0, D=8, and right
side numerator 8, so would require 0≥1. This excludes
even an integer projected solution, and therefore any
201-word repair. An explicit feasible product supplies
200, so its optimum is exact. The earlier fractional
cover bound at 201 alone was not the final proof.

## Replay

Run `./replay.sh` with Python 3.10+. It independently
verifies the box covers, reconstructs all coordinates,
and checks all 12 sparse exact linear-combination
certificates. No LP solver, search, random seed, external
data or Lean is needed. The covers and bound multipliers
were discovered computationally, but only these direct
integer checks are asserted. No improvement of the
global C19 interval 235–245 follows.
