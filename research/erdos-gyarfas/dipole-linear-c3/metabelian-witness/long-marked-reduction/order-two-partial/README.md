# Order-two marked quotient with trivial repeated-marker action

In the two-row order-two marked quotient, let the repeated matching
relative to the identity act by translations a and b on the two
rows. In the gauge where the first row-switch matching is identity,
let the other row-switch map be V(x)=Ux+v. This holds for the
original affine metabelian action when its linear part T on the
repeated mark is identity. Assume the actual derived subgroup acts
transitively within each marked row, as it does in the marked
Schreier model. Then every finite such graph has a dyadic cycle.

Work first on an odd fiber F. Simplicity forces a,b nonzero. Keep
only the identity row switch, with all local matchings. If b=±2a,
a four-edge local path on the first row, a two-edge path on the
second row and two switch edges form a C8. If b∉{0,±a,±2a}, the
literal tape 1010201201012102 gives a simple C16. In particular,
the two row-0 left lanes use coordinates {0,a,2a} and
{b,a+b,2a+b}; the right lanes use their corresponding two points.
The row-1 right lanes use {0,b} and {2a,2a+b}; the intermediate
left coordinates are 0 and 2a. These sets are disjoint whenever
required: 2a≠0 on an odd group, and a=2a cannot hold for nonzero a.
The orientation of the second row is immaterial. Under no dyadic
cycle, therefore, b=±a.

Ignore the first row switch instead and identify the rows using V.
This time the two translated local gains compare as Ub and a,
and the same argument gives Ub=±a. Thus ⟨a⟩ is V-linear-invariant.
On the acted-on set with fibers F/⟨a⟩, the repeated mark is now
the identity and all marks commute. The derived group was
transitive on each original row and acts trivially on this
quotient, so F=⟨a⟩. On this odd cyclic group U=±I. If U=-I,
V has a fixed point, giving a simple C4 with the row switches and
the identity. If U=I and b=a, the two marks already commute on
the unquotiented two rows, again contradicting derived transitivity.
We must have U=I, b=-a.

Write |a|=n (odd ≥3) and v=m a. If m=0 the tape 2020 is a
C4; for m=1 use 2021; for m=-1 use 2120. Those tapes visit four
different outer sites; the closing relations are v, v−a, v+a.
If m is any other residue then n≥5. Two C16 tapes suffice:
0101012101201202 and 0101012120120102. Their formal endpoints
are zero for arbitrary v when the row shifts are a and -a.
The checked same-outer-site collision differences with no v
component are nonzero multiples of a of magnitude at most 3.
The first tape's other collisions require m in {-2,-1,0,1};
the second requires m in {-1,0,1,2}. Since n≥5 the two exceptional
sets intersect exactly in {-1,0,1}, already solved.

For even finite F, project to its odd quotient by the characteristic
2-primary subgroup. This preserves derived transitivity and the
trivial T condition. A projected repeated pair gives a dyadic
cycle in the original by the finite affine 2-primary lift; if not,
the simple projected theorem and same lift apply. More generally
the same argument applies whenever T induces identity on the odd
quotient (for example, its displacement image is 2-primary).
This is not the full arbitrary index-two affine problem.

In particular this covers a fiber of odd prime order, since a
nonidentity additive automorphism there has T-I invertible,
which would force a fixed point of a repeated-mark map and make
the original matchings non-distinct. It also covers cases where
the two local pair comparisons commute, as shown in [COMMUTING.md](COMMUTING.md).
