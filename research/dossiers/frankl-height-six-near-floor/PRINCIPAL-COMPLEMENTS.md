# All principal complements have size at most two at minimum height six

**Proposition.** In an empty-set-free strict-majority counterexample
of inclusion height at most six, minimum first by number of members
and then by universe size within that class, let C_a be the union
of all members avoiding a, and M_a be its complement in U. Then
|M_a|≤2 for every coordinate a. There is no upper restriction
on the number of members. This is a structural reduction, not a
height-six proof.

Use [Tian's height-preserving minimality](https://arxiv.org/html/2608.25147v1#S2)
and the elementary large-closure argument in [EXCLUDE-FLOOR.md](EXCLUDE-FLOOR.md).
No external height-five theorem is needed for this reduction.
In particular the even family size is 2t, maximum occurrence is t,
and t=2n−1+s with s≥0. The companion paper proves, by deleting
a coordinate without a one-point trace when necessary, that if
|M_a|≥3, the a-avoiding family has height at most three. Its
larger-slack extension proves that no actual cross complement
can contain such an a. We use that assertion at arbitrary s:
p=N11−(n−1) satisfies 2p≤s.

Pick critical x and an undominated strict-majority partner y in
the x-avoiding family. That family is nonempty, union-closed,
of the allowed height and strictly smaller, so has a strict
majority by minimality. Critical x is
undominated by separation and frequency; hence all C_a for a≠x,y
contain both x,y. Put D=|F11|=n−1+p, q=t−f(y), and d=|F00|=D+q.
Since x is critical and y is a strict majority of its avoiders,
t>2d. The single-present sizes are X=t−D and Y=t−d, so X=Y+q
and X+Y>t. In particular both are nonzero.

For a outside {x,y} with |M_a|≥3, at least one single-present row
omits a since X+Y>t≥f(a). Not both single fibers can contain
an a-avoiding row: their union would give an actual cross
complement containing a. The a-avoiding 00 sets have height at
most two: any chain in them extends strictly by joining its top to
a suitable a-avoiding single-present row, staying in the a-avoiding
family of height at most three. Their support is at most
n−2−|M_a|, since x,y are outside M_a, hence their number is at
most n−1−|M_a| (a height-two union-closed family on m points has
at most m+1 members). Thus f00(a)≥p+q+|M_a|.

Let A,B be the untrimmed a-miss counts in X,Y, c its miss count in
F11 and δ=t−f(a). The exact frequency equation is
f00(a)=A+B−Y+c−δ. Deficit cancellation gives c−δ≤1+p.
Since at least one of A,B equals zero and X=Y+q, this bounds
f00(a)≤q+1+p, contradiction.

For a=y the whole 00 family avoids y. If |M_y|≥3, append
any x-only row by union to a 00 chain; the result still avoids
y. Then F00 has height at most two on at most n−|M_y|−1
points (x lies outside M_y because there is an x-only member).
It has at most n−|M_y|≤n−3 members, contradicting d≥n−1.
The case a=x uses a y-only row symmetrically.

By separation the containment order of occurrence classes
therefore has no three-point chain and no element can strictly
dominate two others. Its nontrivial components are rooted stars
with the common dominated coordinate at the center. All omitted
coordinate sets respect this order: omitting a dominator also omits
its subordinate. This reduction does not bound the number or size
of the nonprincipal complements in a general cross table.

## Verification scope

An independent proof audit checked the unrestricted slack, the two
chosen-coordinate cases, and the use of minimality in place of
a height-five theorem. No priority claim is made. The arithmetic
and the finite height-two cardinality lemma replay with Lean 4.34.1
and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612:

- `lake env lean /absolute/path/to/PrincipalComplements.lean`
- `lake env lean /absolute/path/to/HeightTwoFiber.lean`

No sorries, custom axioms, or native decisions are used. The
outer minimality and chain/fiber reductions are paper arguments,
not an end-to-end Lean theorem.
