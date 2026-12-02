# A comparison lower bound via an implicit root

**Written theorem.** Let P be the partite weighted hyperclique
polynomial with fixed h≥2, k=h+s, 1≤s<h. Given arbitrary
positive real weights x and an independent real threshold z,
deciding P(x)≥z or P(x)=z in the arithmetic comparison model
below takes time T and W live arithmetic words satisfying
```
                  T (W+1)^(1+ceil(h/(h−s))) = Ω(n^k).
```
In particular exact comparison to a supplied weight for
weighted triangle counting has T(W+1)^3=Ω(n³).
This includes bounded-error randomized algorithms with
bounded time, and uniform expected time if workspace is
bounded on every run. There is no implication for Boolean
graphs, fixed threshold zero on positive weights, output
approximation, or bit-level machines.

The machine uses +,−,×,÷, finite-outcome order/equality
comparisons, and charged read-only scalar probes; each
instruction has fixed probe locations, selected adaptively
by control flow. No floor, digit operations, uncharged state,
or writable/catalytic input. Input-independent random
constants are allowed. We use the same selector blocks
and register-width model as in
[the arithmetic register lower bound](OBLIVIOUS-ARITHMETIC-REGISTERS.md).

## 1. A predicate with the implicit root z=P(x)

A fixed tape has finitely many traces of length ≤T. Along a
valid trace every queried arithmetic predicate is the sign
or zero status of a rational function of x,z. A predicate
identically zero along the full rational trace is harmless.
Call a nonidentically zero predicate F on a trace relevant
if its numerator is divisible by z−P(x), the trace prefix
through this predicate occurs on the hypersurface at some
x in the input domain, and all its arithmetic operations
are defined there. In particular the denominator of F
and all intermediate divisors are nonzero at generic
points of the hypersurface. On any fixed tape with no
relevant predicate, the following holds for almost every
x in [1,2]^p, where p is the number of raw weights.
A well-defined run on (x,P(x)) has no vanishing comparison
except identically zero rational predicates. Indeed the
remaining exceptional x occur in the union of the zero
sets of finitely many nonzero specialized numerators and
have measure zero. The actual run, including all its
input probes, is then stable for small changes in z:
each valid nonzero denominator and each tested strict sign
is stable along its finite path, and the identically zero
predicates stay zero. Hence this tape cannot answer both
(x,P(x)) and (x,P(x)+δ) correctly for all small positive δ.

In the deterministic case success on both forces a relevant
predicate. In the randomized case, for each x and δ>0,
the same random tape succeeds on both these inputs with
probability at least 1/3 by the union bound when pointwise
success is 2/3. If no tape had a relevant predicate, averaging
over continuous uniform x and applying dominated convergence
as δ→0 would give joint success probability tending to zero:
on each fixed tape stability holds almost everywhere, so it
holds almost everywhere in the product by Fubini. This is a
contradiction. Measurability is the usual requirement for
the randomized real model. For uniform expected T, truncate
at 24T, output failure on timeout, and use Markov so joint
success is still at least 1/4. Work on the selected prefix of
one tape; no efficient procedure for finding it is needed.

Thus a fixed read schedule of O(T) length and W+O(1) space
evaluates a rational F such that over characteristic zero
```
         F(x,z)=(z−P(x))^e Q(x,z),    e≥1,
         Q(x,P(x)) generically finite and nonzero.
```
A predicate with two operands is replaced by their difference
using one extra word. Division by generically nonzero values
is allowed as before. Multiplicity e can be enormous; do not
differentiate e times.

## 2. Approximate the implicit root at constant overhead

Write d=deg P (constant for fixed h,k). Introduce independent
public basepoints c for the raw weights and an infinitesimal
public ε. Initialize z_0=P(c)+ε, using the known field constant
P(c), and take a fixed number of iterations of
```
      z_(i+1) = z_i − e F(x,z_i)/F_z(x,z_i) + a_i ε^(d+1),
```
where a_i are fresh independent public constants. A pair of
registers per original register stores its value and its
partial derivative with respect to z, by the elementary
field rules. For each pass seed derivative 1 at a z probe
and 0 at every x probe; do not differentiate the incoming
z_i as a function of x. So this evaluates the frozen prefix
and F_z with constant factors in space and time. Keep z_i as
a single extra word between passes. The independent ε or
a_i ensures all calls and the resulting divisions are
generically defined even if an unperturbed step would hit the
root exactly. The multiplicity e is just a scalar literal.

As a rational map the Newton update, before adding the fresh
perturbation, has error exactly
```
 (z−P)^2 Q_z / (eQ+(z−P)Q_z).
```
The denominator here is a unit at (x,z)=(c,P(c)). Thus the
map is regular in that local ring, even if its evaluation
uses divisions singular at ε=0. With ideal I generated by
ε and all x_i−c_i, induction gives
z_i−P(x)∈I^min(2^i,d+1). After ceil(log₂(d+1)) passes the
final rational output R(x,ε) differs from P by I^(d+1).
At x=c, with ε treated as a formal field parameter rather
than set to zero during execution, every divisor is nonzero.
In the initial pass z_0 is transcendental over the basepoints;
in subsequent passes z_i contains its newest independent a_i
affinely with nonzero coefficient ε^(d+1). This establishes
generic well-definedness for the tagged execution, not just
regularity of its final output.

## 3. Recover rank without extracting a limit from a packet

Run the original square-zero tag construction with the same
basepoints c and with ε kept in the public ground field.
It applies to R's repeated fixed read schedule, counting only
actual reads to each B_u. All register constant components
are public, as are the same small transition packets when
viewed as functions of the private D. The packet bound did
not use the final output's correctness as P.

For each key u and address y, decode the full tagged
coefficient with its basis selector values, divided by the
known product of basepoints of unselected faces. The decoded
rational function L_y(D,ε) satisfies L_y(D,ε)=D[y]+O(ε).
Indeed a term of I^(d+1) cannot survive all the square-zero
tags (at most d tags) without an ε factor. This uses the
local regular expression for R−P, not its implementation
with apparently singular intermediate divisions.

Do **not** argue that the packet field contains the constant
coefficient of each decoded series: a single ε-dependent
scalar can encode arbitrarily many coefficients. Instead
take the Jacobian of all L_y with respect to all D addresses
over the field of rational functions of ε. Its determinant
equals 1 modulo ε, hence is nonzero. All L_y factor rationally
through the **same** private packets. By the chain rule
their rank is at most the number of private scalars over
this field. It follows that each block requires n^h scalar
parameters, exactly as for formal numeric computation.
The O(T) compiled schedule necessarily reads all D entries
at least once since its decoded limits depend on them; thus
the additive n^s in the interval count is absorbed again.
Sum over disjoint blocks and obtain the bound.

The multiple-root Newton step is a standard ingredient of
[Bürgisser-style approximate factor extraction](https://arxiv.org/abs/1812.06828).
Here it is used at constant **register** overhead and combined
with a Jacobian that remains full rank before an ε limit.
An exact check over F_101 verified the step identity in
364,610 cases with unit denominator, roots 0 through 100,
multiplicity 1 through 26, and affine Q=q+z−P with q=1
through 14. This checks the scalar algebra only. No Lean,
independent review, or priority claim.
