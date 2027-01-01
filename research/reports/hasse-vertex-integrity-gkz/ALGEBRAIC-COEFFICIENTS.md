# Arbitrary coefficients of nonsingular algebraic series and grammar counts

**Theorem.** Given an explicit rational polynomial system
H(x,Y)=0, a rational solution Y(0)=y0, and an invertible Jacobian
∂_Y H(0,y0), compute any specified multivariate coefficient of the
unique formal branch at this origin in deterministic

```
       f(number of variables, degree H) · poly(input bit size, 1+|b|_1)
```

bit time. The polynomial exponent is absolute; b is not required to
lie on a diagonal or fixed ray. A rational, nonsingular supplied
origin branch is essential to this statement. The claim does not
cover arbitrary singular equations or polynomial time in a binary,
potentially exponentially large index. The reduction combines
standard formal residue inversion with the
[rational-coefficient algorithm](RATIONAL-COEFFICIENTS.md), not a new
form of Lagrange inversion.

**Corollary.** For an explicitly given ordinary grammar in Chomsky
normal form, the count of parse trees with prescribed terminal counts
is fixed-parameter tractable in the number of nonterminals alone,
using the total word length as unary size. The alphabet size need not
be a parameter. Under the promise of unambiguity the result counts
distinct words. On ambiguous input it counts derivations, not distinct
strings. Epsilon, if admitted by the CNF convention, is handled
separately at length zero.

## Proper systems and a single rational function

Subtract the given y0 from Y. Let J=∂_Y H(0,y0) and set

```
       Φ(x,Y) = Y − J^(-1) H(x,y0+Y).
```

Then Y=Φ(x,Y) is equivalent to the original normalized system,
Φ(0,0)=0, and ∂_Y Φ(0,0)=0. For a nonempty target degree N,
introduce a single t and solve Y(t)=t Φ(x,Y(t)) t-adically, with
zero constant in t. Its rooted ordered expansion has one node
per chosen monomial of Φ. A node with no x-degree has arity at
least two, by the normalization. Every other node contributes at
least one to N. If q counts the latter and r the former, then
q≤N and the number of child edges q+r−1 is at least 2r.
Thus q+r≤2N−1. This applies term by term even if coefficients
are signed; there may be cancellations but no omitted larger
trees. At any fixed positive x-degree, substituting t=1 therefore
takes a finite sum of t-coefficients. It satisfies the original
proper recurrence and gives its unique zero-constant formal branch.

Let s be the number of unknown series and y=(y_1,…,y_s) be new
variables. The ordinary Laurent constant term for the j-th series is

```
   Y_j(t) = CT_y
       y_j det(I − t ∂_y Φ(x,y)) /
       ∏_i (1 − t Φ_i(x,y)/y_i) ,
```

with inverse factors expanded t-adically. This is the formal
change of variables w_i=y_i−t Φ_i(x,y) in the residue of
y_j det(Dw)/∏_i w_i. The inverse exists t-adically because the
change is the identity at t=0, and its value at w=0 solves the
marked system. For a direct justification of residue invariance
in this setting, check each Laurent monomial w^a with the
volume differential dw_1∧…∧dw_s. If some a_i≠−1, this is
an exact differential of a form using w_i^(a_i+1)/(a_i+1),
so its residue in y is zero; partial derivatives have zero
residue in their differentiated variable. If all a_i=−1, write
dlog w_i=dlog y_i+dlog(1−t Φ_i/y_i), where the second term is exact
as the derivative of the t-adic log. All summands in the wedge
product with at least one exact factor are exact. The remaining
product of dlog y_i has residue one. Everything is coefficientwise
in t, so negative powers at a fixed t-degree cause no convergence
problem. This is the usual Jacobi residue argument; see
[Xin's formal residue theorem](https://arxiv.org/abs/math/0409190)
and [Goulden–Kulkarni on Lagrange–Good inversion](https://uwaterloo.ca/math/sites/default/files/uploads/documents/gkulkjcta1997.pdf).

Now replace t by u ∏_i y_i in the integrand. Its denominator is
the polynomial product of

```
       1 − u (∏_(h≠i) y_h) Φ_i(x,y).
```

All exponents are nonnegative and its origin value is one.
The numerator is y_j times the determinant with the same
replacement. At t-degree m, this replacement adds m to each y
exponent. Thus the diagonal y=(m,…,m) selects exactly the old
Laurent constant term. The desired coefficient is the sum, over
1≤m≤2N−1, of the rational coefficients with indices
(x=b,u=m,y=(m,…,m)). The rational numerator and denominator have
degree and number of variables bounded by the system parameters;
their integer/rational coefficient lengths grow by only a
parameter factor times a polynomial in the input length. There
are O(N) queries and each has total index size O(sN+N).
For N=0, output the supplied y0 coordinate. This proves the stated
uniform-exponent bit bound.

## CNF and unbounded alphabet

For grammar productions A→a or A→BC define Φ_A as the sum of x_a
and y_B y_C over those productions, respecting any rule weights
if used. The proper expansion counts ordered labelled derivation
trees. Every nonempty CNF tree on N leaves has exactly 2N−1
production nodes, so only one rational coefficient is needed.
This size identity and the diagonal comparison are kernel-checked
in [BinaryTreeProductionSize.lean](BinaryTreeProductionSize.lean).

To remove alphabet size from the parameter, classify terminals by
the subset of nonterminals having a terminal rule to that symbol.
There are at most 2^s types for s nonterminals. Use their summed
quotas as the new target. Each compressed parse tree has precisely
the product of the within-type multinomial numbers of expansions:
assign original symbols in the same type to that type's leaves,
without changing any ancestor or rule compatibility. A positive
quota for a symbol with no terminal rule gives zero. Duplicate
identical rules are not needed in the ordinary grammar statement;
if representing rule multiplicities, instead group by the vector
of terminal production multiplicities and count the distinct
rule copies. With unrestricted multiplicity profiles this last
variant does not have the same states-only type bound.

[Kiefer and Luttenberger](https://arxiv.org/abs/1112.2864) treat
this commutative ambiguity semantics in their extension of Parikh's
theorem. [Haase, Kiefer and Lohrey](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2017.12)
study counting and comparing Parikh-image multiplicities, also in
the binary encoding. The claims here are on the exact
uniform-exponent unary-value algorithm and on the supplied
nonsingular algebraic branch, not those previous semantic and
complexity classifications. Primary-source index checks were made
on 2026-11-30. Direct Google retrieval was unavailable and no
priority is claimed.

## Verification

The [CNF prototype](cfg-parikh.py) constructs the determinant and
denominator explicitly and compares the rational lift to a separate
recursive split-of-leaves counter. Its replay covers 67 randomly
generated nonempty cases with multiple mutually recursive rules,
14 signed proper-system targets, three literal Wilson+CRT cases, and an actual exact transport
fixture. Some test fixtures are deliberately ambiguous. Lean
verifies the production size and diagonal index relation, not the
formal residue theorem, generic transport complexity or end-to-end
grammar reduction.
