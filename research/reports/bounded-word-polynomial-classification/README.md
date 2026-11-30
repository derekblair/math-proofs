# Computable rational degree of the minimum in the polynomial ambiguity regime

Let A be a fixed ordinary epsilon-free NFA with d states. For each
length n accepted by at least one word write m(n) for its minimum
positive number of accepting runs at exactly that length. There is a
computable eventual period P such that every large accepted residue is
either in the known stretched-exponential regime, or has a computable
rational polynomial degree α. On the latter residues,

```text
Ω_A(n^α / (log(n+2))^C) ≤ m(n) ≤ O_A(n^α),
lim_{n→∞, n≡a (mod P)} log(m(n))/log n = α.
```

Here C is effectively bounded in terms of the automaton. The possible
polynomial degrees are 0 and the rationals ≥1: the linear gap excludes
(0,1), and the [realization theorem](../bounded-word-polynomial-spectrum/)
provides every rational ≥1. Degree zero is the bounded regime.
This is a minimum over words. **No global upper bound on the ambiguity
of other words is assumed.** An exponentially ambiguous automaton can
have residues in the polynomial-minimum regime. The result does not
remove the polylogarithmic error or claim a full asymptotic equivalent.

The [preceding exact-length analysis](../bounded-word-poly-pump/EXACT-LENGTH.md)
provides the eventual period and comparison of each exact minimum to its
same-residue tail minimum by a universal constant. The [three-regime
analysis](../bounded-word-poly-pump/) provides the computable distinction
between bounded, polynomial and at-least-stretched-exponential residues:
in a polynomial residue the minimum is O_A(n^(d−1)). Refine P to a common
multiple of the periods in these results. The remaining task is to
classify the degree within a polynomial residue.

## Active-context compression

Fix an accepted word w of length n whose accepting count F is polynomial
in n, for example an exact minimizer on a polynomial residue. Write M_v
for the nonnegative integer matrix that counts runs on a factor v. Clip
the entries at 2; clipping is a homomorphism for matrix multiplication
in the saturated semiring because all entries are nonnegative integers.
Use [Simon factorization forests](https://arxiv.org/abs/0710.5130) for the
morphism to clipped matrix types together with length modulo P. There is
a computable constant height H. An internal node either is binary, or
has all children of the same idempotent type and at least three children.
For every nonempty realizable type T choose a fixed nonempty shortest
representative Y_T. Its original unbounded matrix entries are constants.

For an occurrence v inside x v y, let R be the set reachable via x and
L the set from which y reaches a final state. The **active rectangle**
is R×L. Every entry of M_v there is at most F: one can prepend and append
fixed compatible prefix/suffix runs. Individual entries outside this
rectangle may be exponentially larger; they are never compared.
The aim is to compress each factor to a bounded-height parametric word
of the same clipped matrix and length residue, such that:
* all counts on the active rectangle are at most a height-dependent
  constant times the original;
* length decreases by at most a power of log(n+2);
* length is at most a height-dependent constant times the original.

Letters do nothing. At a binary node use both compressed children.
For E_i their fixed Boolean supports, the contexts of the two children
are (R,E_2 L) and (R E_1,L). Any intermediate state in a nonzero product
term for the parent rectangle lies in R E_1∩E_2 L, so both bounds
apply termwise. Length comparisons compose.

At an idempotent node, let T be the common clipped type, E its Boolean
support, and v_1,…,v_m the child factors. The residue component of an
idempotent is zero. Every interior child has context (R'=R E,L'=E L)
by idempotence; all boundaries between children that contribute to an
active entry use states in U=R'∩L'. All products over a nonempty
consecutive block of children still have type T.

**Heavy case.** If there is u∈U with T(u,u)=2, each of the m−2 interior
children offers at least two u-to-u paths. Fix routes to and from u via
the outside and first/last children. Then F≥2^(m−2), so m=O(log(n+2)).
Keep a longest child, recursively compressed in its actual context,
and replace each nonempty gap to its left and right by Y_T. Each short
gap has no larger than a global constant multiple of the original on
every entry (same support, and original positive entries at least
one). The one child comparison applies with the same active context,
because support is preserved. The length loss is at most a logarithmic
factor. The same single-child argument is used in the light case
if the first or last child alone contributes at least a third of
the node length, without needing a logarithmic arity bound there.

**Light case.** Otherwise the live support E restricted to U has no
directed cycle on distinct vertices. A cycle would make the full
idempotent relation complete and reflexive on that component; two
intermediate states in T² would then force a heavy live diagonal.
Positive stationary entries of T restricted to U are exactly one.

The interior children supply at least a third of length. Bucket
their compressed versions by dyadic length and dyadic entries on
R'×L' (zeros are fixed by type). Since the compressed counts there
are at most a constant times F, there are at most a power of log(n+2)
buckets. Choose a bucket maximizing total compressed length, keep
every other occurrence in its sequence of positions, and let B be
one compressed representative from that bucket. Kept occurrences
are separated by a nonempty original gap, and both outer gaps are
nonempty because the occurrences are interior. If k are kept, the
new word is

```text
Y_T (B Y_T)^k.
```

Compare against the original product grouped along exactly the
same sequence of k kept children and k+1 nonempty gaps. Every
replacement block has the same clipped type T, hence the same
support. Along each counted route, each internal state is in U,
and any stationary factor there has weight exactly one in both
products. There are at most d−1 strict moves among internal states
because E restricted to U has no directed cycle on distinct states.
The first and last grouped factors have at most two additional
boundary moves; they use fixed Y_T. A kept-child move's weight
in the new product is at most twice the corresponding compressed
child's (same dyadic bucket), hence at most a constant times the
original child's weight. A gap has the same entrywise constant
bound. Thus each new term is at most a fixed constant factor of
its original term, independently of k. Sum over the identical
support trajectories. No exponentiation of the approximation
factor over the number of repetitions is needed. Spacing retains
at least half of the bucket options, and all lengths in the bucket
differ by at most two. The length loss is at most another polylog
factor, with the required constant upper bound. This completes
the bounded-height induction.

### A missing-gap counterexample

The spacing guard cannot be omitted. In dimension four, let B_H
have diagonal one, all strict upper entries two except B_H(0,1)
and B_H(2,3), both H≥2, with all lower entries zero. Let C have
the same entries with H=2. The clipped types of B_H and C are
identical and idempotent, with unit stationary weights.
Nevertheless (B_H²)(0,3)=4H+4, whereas (B_H C B_H)(0,3)≥2H².
An inserted middle short buffer cannot compare to an empty original
gap. These factors all occur in a fixed four-state polynomial
weighted automaton with matrix letters X=I+e_(2,3),
Y=I+e_(0,1), C: B_H=X^(H−2) C Y^(H−2).

## Finite template family and monomial orders

The allowed compressed expressions can be enumerated without knowing
the optimal word: at each height and constant annotation (type,R,L)
allow a letter, binary concatenation with its supplied contexts,
one recursively chosen child with any appropriate fixed caps Y_T,
or the variable light power pattern above. Types and contexts are
finite. In a power pattern all repeated copies of B have the same
template **and the same parameters**. Thus the family is finite
at fixed height H, though possibly large. Preserved clipped types
ensure that every parameter choice in a final accepted template
gives an accepted word of the right residue. Each length is a
positive polynomial in its integer power parameters.

For each active entry, its count is either identically zero or
within constant factors of a polynomial with nonnegative
coefficients, after finitely many small-power cases are split off.
Induct on templates. Fixed caps and binary concatenation multiply
and sum such polynomials on the relevant rectangles. For
Y_T (B Y_T)^k put the first and last Y_T outside and use the form
Y_T (B Y_T)^(k−1) B Y_T. The powered core has active states U;
intermediate states there never leave U by Boolean stability.
It has fixed acyclic nonloop support and each allowed self-loop
has multiplicity one, across all choices of the parameters of B.

A walk in the powered core uses a strict state chain with s
moves, s≤d−1. If h states along that chain have self-loops, the
number of placements of its k−1−s stationary steps is
binom(k−1−s+h−1,h−1) when h>0. The strict-transition weight is a
product of the corresponding block entries, independent of
stationary placements. If h=0, the chain can contribute only
when k−1=s. Split off exact small k and write k=2d+x for the
remaining k with x≥1. For h>0 the binomial factor is within
constant factors of x^(h−1). This gives positive monomial
comparability by induction and commuting repeated uses of the
same parameters. The fixed caps and the trailing B are composed
using their active rectangles. Exponentially many off-context
runs are immaterial.

## Rational optimization and exact lengths

Consider any accepted unbounded template with integer parameters
x_i≥1, length polynomial L(x) and count comparable to positive
polynomial F(x). Let A and B be their finite exponent sets.
Every parameter occurs in some length monomial, after eliminating
unused parameters. For each a∈A solve the rational linear program

```text
minimize γ
subject to y≥0, a·y=1, a'·y≤1 (a'∈A), b·y≤γ (b∈B).
```

Take the minimum over the feasible programs and all the finitely
many unbounded accepted templates. It is a computable rational α.
For arbitrary x with M=max_{a} x^a>1, take y_i=log x_i/log M;
it is feasible for a maximizing monomial. The count is at least
a constant times M^α, hence at least a constant times length^α.
A compressed minimizing length-n word has length at least
n/polylog(n) and count at most a constant times m(n), so yields
the asserted lower bound. Bounded templates cannot account for
these lengths for large n.

Conversely choose an optimum template and LP vector. Substitute
x_i=ceil(C_0 n^y_i) for a fixed sufficiently large C_0.
The maximizing length monomial has exponent one, so generated
length N≥n; all other monomials have exponent at most one, and
N=O(n). The count is O(n^α). Its length is in the desired residue
by the fixed clipped type and residue constraints. Apply the
constant-factor prefix shortening theorem to obtain the exact
length n upper bound. These bounds prove the claimed limit.

## Evidence and limits

The finite arithmetic checks verify the local light/heavy matrix
comparison and template walk counts on exact fixtures. The replay
exhausts 643 clipped idempotent three-state types, with 7,408 live
context checks and 33,820 light-power entries compared to the closed
strict-chain formula. The main
factorization, liveness, and rational-LP argument above is a written
proof, not a full Lean development. Interactive Gemini 4 Neon xhigh
suggested the global-polynomial buffered-template compression; the
active clipped-context proof removes that extra hypothesis. See
[Colcombet–Daviaud–Zuleger](https://www.irif.fr/~colcombe/Publications/MFCS14-colcombet-daviaud-zuleger.pdf)
for the analogous max-plus monomial-order machinery, and note that its
log-count transfer does not resolve polynomial degrees. Direct live
Google verification was unavailable. No priority claim.
