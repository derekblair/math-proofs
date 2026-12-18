# Exact linear-extension counting by Hasse vertex integrity

**Theorem.** Exact counting of linear extensions of an explicit
finite poset is deterministic fixed-parameter tractable in the
vertex integrity of its undirected Hasse graph. More explicitly,
if deleting h vertices leaves components of order at most s, the
count can be computed in f(h+s)·poly(n) bit operations, with an
absolute polynomial exponent. The modulator need not be supplied.

The result extends the vertex-cover case (s=1), which is the
cover-graph version of the question in
[Eiben, Ganian, Kangas and Ordyniak, ESA 2016 §5](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2016.39).
It is not a treewidth algorithm. The argument is a reduction to a
normal A-hypergeometric polynomial over the rationals, followed
by exact, specialized contiguity. It does not assume that a
single generic Gröbner basis remains valid at integer parameters.

## From a poset to bounded-degree gap polynomials

Fix an allowed linear order of the h anchors. In the order
polytope, condition on their increasing coordinates, and write
z₁,…,z_d for the gaps with d=h+1 and sum(z)=1.
Every Hasse edge is either within one outside component,
between it and an anchor, or internal to the anchor set.
Consequently the outside components are independent volume
factors at fixed anchor coordinates. Constraints from comparable
vertices in different residual components are already implied by
these Hasse inequalities.

For a component of size s_t, enumerate its anchored local
extensions and allocations of that extension into the d gaps.
For any allocation with gap occupancies a_i, its volume is
z^a / product(a_i!). Thus its volume Q_t is homogeneous of
degree s_t and P_t=s_t!·Q_t has nonnegative integer
coefficients. Each local extension is an ordering of the
distinct original component labels. Enumeration costs only a
function of h+s. There are only that many possible polynomials:
their degree is bounded and their coefficients come from a
bounded number of local choices. Group identical (s_t,P_t)
into types with multiplicities N_t.

Let D=sum(s_t N_t)=n−h. For this anchor order, the number of
linear extensions is

```
  L = sum over |a|=D of [z^a] product_t Q_t(z)^N_t · product_i a_i!.
```

Indeed, the integral of z^a over the standard h-simplex in
h free coordinates is product(a_i!)/(D+h)!, and each labelled
linear extension is one order-simplex of volume 1/n!.
Sum L over the at most h! legal anchor orders.

## Wilson lift into a normal configuration

Choose a prime p>n. Expand P_t(z)=sum_a c_(t,a) z^a over **all**
degree-s_t monomials, including missing monomials with c=0.
For each such monomial take a column (e_t,a), and for each gap
take a slack column (0,e_i). Call this integer configuration A.
Use the target parameter

```
   beta = (N_1,...,N_q, p−1,...,p−1)
```

and assign the monomial variables weights c_(t,a), and slack
variables weight 1. The corresponding factorial-normalized
A-hypergeometric polynomial is

```
   Z_A(beta;x) = sum_{u>=0, A u=beta} product_j (x_j^u_j/u_j!).
```

Once the monomial occupancies are chosen, the slack in gap i is
forced to be p−1−a_i, where a is the resulting combined degree.
It is always nonnegative because D<p. Wilson reflection gives

```
  a_i! = (−1)^(a_i+1)/(p−1−a_i)!  (mod p).
```

The sign of their product is (−1)^(D+d), independent of the
monomial. The exact residue is therefore

```
 L = (−1)^(D+d) · product_t [N_t! / (s_t!)^N_t]
                       · Z_A(beta; c,1)        (mod p).
```

All coefficients in this target rational expression have
denominators prime to p: each factorial entry has argument
less than p. Thus rational evaluation followed by reduction
is valid even if an intermediate matrix denominator happens
to be divisible by p.

### Why the deliberately dense configuration is normal

In coordinates (M,b), its nonnegative real cone is described
by M_t≥0, b_i≥0 and sum_i b_i ≥ sum_t s_t M_t.
Necessity follows from column degrees. For sufficiency over
the reals, distribute the prescribed total monomial mass
among the gap capacities, then put unused capacity into slack;
the convex hull of the complete degree-s_t compositions is
the degree-s_t simplex for each t.

More importantly, an integer (M,b) satisfying these inequalities
can be made the sum of columns. Take M_t individual requests
of size s_t. For each request, greedily allocate s_t integral
tokens across gaps with spare capacity. All its degree-s_t
allocations are available as columns, independent of what
their eventual weights are. Fill remaining capacities with
slack columns. This gives an explicit nonnegative path from 0
to beta, with O(d p + sum N_t) columns. The columns span the
full integer lattice, since each slack is a coordinate unit,
and any monomial column minus its gap units is (e_t,0).
Thus the semigroup is saturated, i.e. A is normal. Also the
linear functional sum b_i + sum(1−s_t)M_t equals 1 on every
column, so the configuration is homogeneous off the origin.
Normality can fail if zero-weight columns are deleted. For
example, with one quadratic type and two gaps, retaining only
degree tuples (2,0) and (0,2) leaves (1,1,1) in the cone and
integer lattice, but not in the semigroup: a single quadratic
request cannot fit two unit capacities without the (1,1) column.

## Exact evaluation at the integer parameter

We use the following standard facts from
[Saito, Isomorphism classes of A-hypergeometric systems](https://arxiv.org/abs/math/9912213)
and [Ohara and Takayama, Pfaffian Systems II, Theorem 2 proof](https://arxiv.org/html/1505.02947):
the hypergeometric left Weyl ideal H_A(b) is generated by
the toric binomials in the derivatives and the Euler equations
E_i−b_i; its localization over Q(x) has finite dimension.
For a normal homogeneous configuration, the specific
right-multiplication map

```
        M_A(b)  ->  M_A(b + a_j),    P mod H_A(b) -> P·partial_j
```

is a D-module isomorphism for b in the nonnegative semigroup.
This is the individual contiguity isomorphism in the cited
proof, not a claim that their additional hypothesis about
one good generic basis holds. Localization preserves the
isomorphism. These characteristic-zero results are used
only over Q(x), never directly in characteristic p.

At each consecutive parameter b,b+a_j, compute the reduced
left Gröbner basis **at that parameter** over the differential
operator algebra Q(x)<partial>. Use graded lexicographic
order on derivative monomials, and take the respective
standard monomials S_b and S_(b+a_j) as vector bases.
The matrix M_b(x) of the displayed isomorphism is constructed
by reducing s·partial_j for every s in S_b in the new basis.
It is square and invertible over Q(x), though the two
standard-monomial lists need not be identical.

The explicit polynomial identity partial_j Z_A(b+a_j;x)
=Z_A(b;x), obtained by reindexing the defining series,
says that the vector of standard derivatives at b equals
M_b(x) times the such vector at b+a_j. Thus inverse multiplication
advances along the path. At b=0, Z_A(0;x)=1; the value of
every standard derivative is known. The output coordinate
for the derivative monomial 1 gives the desired polynomial.
The presence of that basis element follows because the
localized quotient is nonzero (Z has a nonzero term).

### Why specialized Gröbner computations are a parameter cost

The toric binomial generating set can be computed once
for the fixed A by commutative elimination. For each b,
the defining differential operators have initial derivative
degree bounded only by A. Use the usual left S-polynomial
algorithm for the PBW algebra with commutative derivative
exponent monoid, where partial_i f=f partial_i+partial_i(f)
for f in Q(x). Right differentiations of coefficients lower
the derivative degree. Normal-form division strictly
decreases the derivative monomial and never increases its
total degree, because the order is graded. The derivative
degree of an S-polynomial is at most twice the current
maximum; reduction maintains that bound.

After each nonzero remainder is adjoined, its leading
derivative monomial is outside the previous leading
monomial ideal. For a fixed number of variables and
initial degree, these new leading exponents form a
controlled bad sequence in N^r: the j-th degree is at
most a fixed initial bound times 2^j, and no earlier
exponent divides a later one. The tree of all such
sequences is finitely branching and has no infinite
branch by Dickson's lemma. Thus it has finite, computable
height (enumerate the tree until it exhausts). This
uniformly bounds the number of adjoined operators, the
number of processed pairs and divisions, and the
derivative degrees, independently of b. It is unnecessary
to compute a comprehensive parametric basis. Standard
monomial lists are finite by holonomicity; since each
pure derivative power is hit by the final leading ideal,
their derivative degrees are bounded in terms of the
leading-generator degrees and r.

There are consequently only f(A) rational-function field
operations and bounded-order x derivatives in a basis or
one transition matrix/inverse computation. Starting with
the input integers b_i, all x degrees are bounded by
f(A) and rational coefficient bit lengths are bounded by
f(A)·(1+log(max_i b_i+1)), by direct propagation through
those bounded operations. These bounds are computable
from the controlled tree; they do not hide an exponent
of n that grows with A.

### Exact nonsingular evaluation, including weights equal to zero

All matrices along the chosen path can first be computed
symbolically over Q(x). Collect denominators of their
inverse entries. Every such polynomial is nonzero and
has degree at most B=f(A). To specialize at the desired
weight vector x⁰, evaluate on the single curve

```
       x_i(t) = x_i^0 + t^((B+1)^(i−1)).
```

Use B≥1 and bound each coordinate degree by B. Translation
by x⁰ preserves nonzeroness and the individual-degree
bound; the displayed Kronecker substitution is injective
on the monomials in that bound. Thus no denominator vanishes
identically on the curve. It has at most f(A) roots in t
per path step across all entries. Test integer t>0 and
skip any exact pole. Since Z is a polynomial of total
degree equal to the number of columns along the path,
Z_A(beta;x(t)) has degree at most f(A)·p. A deterministic
set of f(A)·p candidate integers supplies enough good
evaluations, and ordinary rational Lagrange interpolation
recovers its value at t=0, even if t=0 itself is a pole
of individual matrices.

At a candidate t of O(f(A)p), the evaluated transition
matrices have denominators and numerators of
f(A)·poly(log p) bits. Multiplying with a common
denominator per step bounds the bit size of the vector by
f(A)·poly(p) bits; interpolation with O(f(A)p) points
is also rational bit-polynomial. No numerical rounding,
complex periods, infinite precision oracle, or polynomial
expansion with n^{f(A)} monomials is used.

## Total complexity and exact reconstruction

For a fixed anchoring and all of its legal orders, the
number of types and configuration sizes are bounded by a
function of h+s. Choose n+1 distinct primes larger than n
and polynomially bounded in n, by deterministic sieving
and the standard prime-counting bound. Their product
exceeds n!. Evaluate the residue formula for each, sum
over the anchor orders, and reconstruct the unique
integer in [0,n!] by CRT. All factors and number of
steps are f(h+s) times a polynomial in n with absolute
exponent. Empty and singleton instances can be handled
directly.

To find an anchoring without advice, try h+s in increasing
order. For each pair, if some residual component has more
than s vertices, select a connected (s+1)-vertex subset
of it and branch on removing one of those vertices.
Every feasible further deletion must hit that set.
Depth h and branching s+1 give an additional fixed-parameter
factor. The Hasse graph can be obtained in polynomial time
from any explicit input poset.

## Verified scope

The high-level result is a written algorithmic proof, using
the cited mathematical theorems and the specialized basis
argument above. Lean verifies Wilson reflection, its
product sign, and the integer capacity decomposition.
Lean also checks injectivity of the mixed-radix monomial packing.
The first Python replay checks the full modular reduction,
anchor integration and CRT against independent exact
ideal counting on 180 labelled posets, along with
capacity and prime-residue fixtures. A separate exact prototype
uses truncated toric/Euler equations and rational Gaussian
elimination for a genuine two-gap quadratic configuration:
it advances 109 integer parameter shifts and checks all 4,360
computed observations against literal fibres. This is a
worked special case of specialized contiguity, not a general
implementation of the stated FPT Weyl backend. The complete algorithm,
its external algebraic results and its bit complexity are
not formalized end to end in Lean. No novelty priority
is claimed.
