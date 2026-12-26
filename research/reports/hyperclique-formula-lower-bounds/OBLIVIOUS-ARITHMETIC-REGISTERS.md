# A time–space tradeoff for oblivious arithmetic hyperclique evaluation

**Written theorem.** Fix h≥2 and k=h+s with 1≤s<h. In a fixed
read-only straight-line arithmetic register program computing the
formal partite h-uniform k-hyperclique polynomial, let T be its
length and W its maximum number of live arithmetic registers.
For m=ceil(h/(h−s)),
```
                  T (W+1)^(m+1) = Ω(n^k)
```
on n vertices per color. In particular, for the weighted formal
triangle polynomial, T(W+1)^3=Ω(n³). A polynomial exponent
improvement over cubic time in this model requires polynomially
many registers. The statement permits arbitrary reuse, arbitrary
depth, subtraction, and division by generically nonzero values.
It is not a bound for Boolean triangle detection, general RAM
time, value-dependent access, or writable/catalytic input.

Use instructions that load fixed-index input entries or fixed
constants, or apply a field operation to a bounded number of
operands. Every input access is charged; allowing a fixed constant
number of raw operands in an instruction only changes constants.
Correctness is equality as a rational function over a field (one
may extend the coefficient field by public formal constants).
No assumption about syntactic degrees of intermediates is needed.

## A low-degree interface for every interval

Separate the colors into a key K of size s and the free set H
of size h. Keep the free h-face table D. Choose m subsets J_j of H,
each of size h−s, covering H; consecutive pieces with a padded
last piece suffice. Use the selector scopes K∪J_j. For each
key u, the block B_u consists of exactly the variables in
those scopes at key u. These blocks are disjoint.

Fix u. Replace the raw variables by the following inputs to
the given program, using public algebraically independent
basepoints c (one per raw variable) and formal scalar tags:
* the D entries are c + t_0 D;
* the B_u entries in selector scope j are c + t_j S_j;
* all other inputs are their public basepoints c.

Work in the square-zero quotient t_i²=0 for every tag. There
are 2^(m+1) coefficients per register. Every divisor has a
nonzero constant coefficient as a rational function of the
basepoints: it is its value on the generic full raw input.
It can be inverted in the nilpotent quotient by the finite
geometric series, using that constant. This makes a fixed
schedule of O(T) field operations and O(W+1) registers for fixed
h,k, or equivalently defines a constant-size coefficient
transition at each original instruction. A register's constant
component throughout is public. The output coefficient of
t_0 t_1 ··· t_m is the chosen-face multilinear restriction.
For each address y in [n]^H, setting exactly one selector
entry in each scope to 1, at (u, y restricted to J_j), and
all other selector entries to 0 extracts D[y] times the
known nonzero product of basepoints for the unselected
faces of that tuple. Thus queries in this single block can
recover all n^h independent private indeterminates D.

Cut the **original** schedule at every raw query to B_u.
Let R_u be the number of those queries, so there are at
most R_u+1 intervals without them. Both the schedule and
the cut positions are public. For each interval regard the
nonconstant components of the incoming registers as fresh
formal variables of their respective nonempty tag degrees.
Replacing input states by graded variables is legitimate even
for division: every divisor's constant coefficient remains its
actual public value, independent of these nonempty components.

Expand each outgoing coefficient as a polynomial in these
formal variables and raw D entries. Homogeneity in tag degree
persists under every update, including inversion in the quotient.
In particular every term has at most one factor from raw D.
In a term with such a factor, any incoming-state variable has
a nonempty degree contained in the remaining m selector tags.
There are at most m of them. Thus per outgoing coefficient
only O((W+1)^m) monomials in incoming variables can have a
D-dependent coefficient, and over all outgoing coefficients
only O((W+1)^(m+1)) such scalar coefficients. All coefficients
of other monomials are public, obtained by using D=0. The
extra private data can equivalently be sent as the difference
from that public transition on a fixed list of degree-allowed
monomials, padding missing entries by zero.

## Reconstruction and lower bound

The receiver knows the one-time packets made from D for the
intervals. At a block query, it locally loads the selected
value for address y; between queries it applies the supplied
transition to the decoded boundary state. It recovers the
distinguished output coefficient for every y from the *same*
packets. The other public operations may be arbitrarily
expensive; this is an algebraic parameter count, not an
algorithm to run the decoder efficiently. Since n^h independent
indeterminates D[y] are recovered rationally from the private
scalars over the public basepoint field, transcendence degree
forces
```
                n^h ≤ C (R_u+1) (W+1)^(m+1).
```
Sum over the n^s disjoint blocks: Σ_u R_u=O(T). Also T=Ω(n^h)
because the formal result depends on every raw D input, so the
additive n^s is absorbed. This gives the stated bound. The
triangle case uses two singleton selectors, one each for the
row and column indices of D. It needs only eight coefficient
components per register before the interval compression.

The key-cover condition was checked exactly for two labels per
color in 347,480 (key, address, h, s) cases with 2≤h≤9. These
are finite embedding checks, not verification of the algebraic
theorem in Lean. No independent review or priority claim.

## Scope against related results

[Ameli–Mohrin–Nederlof, §4](https://arxiv.org/html/2611.24750v1#S4)
ask for faster counting/detection in polylogarithmic space. The
formal arithmetic theorem above rules out one broad class of
attempts, not that open question. In particular a field
formula agreeing on Boolean inputs need not agree with the
formal polynomial, and our proof uses the latter condition.
[Computing faster with a full memory](https://arxiv.org/html/2610.24377v1)
gives fast triangle counting using polynomially many writable
catalytic bits and logarithmic clean space; counting all actual
state is essential here. Earlier algebraic time–space results
for [the matrix product](https://www.cs.ubc.ca/sites/default/files/tr/1987/TR-87-19.pdf)
have many outputs. The proof here obtains its independent
dimensions from the many *restrictions of one scalar output*.
