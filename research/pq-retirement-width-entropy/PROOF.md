# Width versus immutable unary wraps: exponential and polynomial frontiers

## Scope and statements

Use a fixed finite acyclic graph of unary seed derivations and designated
canonical terminal slot keys. Each vertex has at most one incoming free
edge. Every other edge consumes one independently counted immutable
unary wrap. All persistent private seed words are counted; immutable
metadata is authenticated, carries no additional secret, and changes no
vertex capability. Arbitrary depth, helper vertices, and
history-dependent representations are allowed. The setup is a trusted
clean window; updates erase atomically without rollback and cannot
obtain new secrets from an issuer or a multi-source operation. Quiescent
state consisting of at most s seeds must derive exactly the currently
live slots, under every order of independent one-at-a-time retirement;
ordinary API exposure is through authorized object keys only. Write
W(n,s) for the minimum number of wraps. Assume 1 <= s <= n. All empty
states use no seed.

Put b = floor(n/s), r = n mod s, and f(1)=0,
f(b)=(b-2)(2^(b-1)-1) for b>=2. Then

    2^n <= sum(i=0..s) binom(2(n+W(n,s))-1, i),
    W(n,s) <= (s-r) f(b) + r f(b+1).

In particular,

    W(n,s) >= (s/(2e)) 2^(n/s) - n + 1/2;
    W(n,s) <= n 2^(ceil(n/s)-1).

For any fixed s, log2 W(n,s) = n/s + O(log n) as n grows. This
includes s=2 and 3; the theorem does not claim exact finite optima or
the optimal polynomial prefactor there.

If lambda is any fixed positive real and the available wrap budgets
B_n satisfy log B_n / log n -> 1+lambda, the least feasible protected
width is

    (1/lambda + o(1)) n / log2(n).

Thus the leading constant of the crossover is exact for every
polynomial budget with exponent strictly greater than 1. If B_n=O(n),
the necessary protected width is instead Omega(n). These results use
the same ideal graph model and do not assert any cryptographic lower
bound outside it.

## Full reachability compressed into a laminar marker family

For an actual graph using w wraps, define n+w distinct tokens, even
when some token locations coincide. A canonical terminal has its
slot token. Each paid record e=(a,b) has a token placed at its SOURCE
a; that token is labelled by the full capability C(b) of its
destination. Every slot token is labelled by its own singleton.
Tokens are only a proof device, not additional persistent secrets.

Let S(v) be the set of tokens reachable from v by entirely free edges,
including length-zero paths. Its token labels have union exactly C(v).
One inclusion concatenates the free path and then either the terminal
or the attached paid edge and an arbitrary continuation from its
destination. Conversely on every path from v to a terminal, either
the whole path is free or the first paid edge gives one of these
tokens; its full label already accounts for all later wraps. Unused
or empty labels only make this estimate weaker.

The free subgraph is a directed forest: every vertex has at most one
incoming free edge and the graph is acyclic. If two nonempty S(v)
intersect, one token location has both vertices as free ancestors.
Its free ancestors form a chain, so the two marker sets are nested.
After removing duplicates and the empty set, this is a laminar
family on m=n+w tokens. A laminar family on m>=1 points has size
at most 2m-1: add every singleton and the whole set if missing,
and order by proper inclusion with immediate-child tree edges.
A nonsingleton's children partition it, so there are at least two.
There are m leaves, hence at most m-1 internal vertices. Distinct
nonempty full capabilities are therefore at most D=2(n+w)-1.
This argument is independent of auxiliary depth and of how
histories select the resident seeds.

Exactly 2^n different subsets must be representable: the schedule
can retire any prescribed complement. For each subset its resident
capabilities are a union of at most s entries of the dictionary.
Discarding duplicate capabilities does not change the union. There
are at most sum(i<=s) binom(D,i) such subfamilies, with binom(D,i)=0
above D. This proves the first bound without using online constraints
for the lower bound. The finite binomial formula is stronger than the
real-valued relaxation used below. As s<=n<=D, take x=s/D<=1 and
bound the sum by x^(-s)(1+x)^D <= (eD/s)^s; all terms up to s
are bounded in the generating function since x^i >= x^s there.
Rearranging gives the claimed real lower bound.

## Balanced upper, with valid online updates

Split slots into s disjoint blocks, r of size b+1 and the remainder
of size b. On each block, enroll one vertex for every nonempty
subset. Every one-element deletion between nonempty states is an
arc. Each proper nonempty label chooses one of its entering arcs
as a free edge; all other entering arcs cost one unary wrap.
Generate destination seeds following their chosen free-derivation
arcs in setup, with distinct free derivation domains, and install
the appropriate wraps for other arcs. In each block, retain the
seed for precisely its live subset, or none if empty. A request
changes just its block: derive the child then atomically erase old
seed, or erase it without producing a child when its last slot
retires. No previously retired label is reachable from any
surviving block. This performs every independent schedule, not
merely a static dictionary representation.

On a block of size m, there are 2^m-1 labels and
m*2^(m-1)-m arcs. Exactly 2^m-2 are free. Subtraction gives f(m).
This is the same canonical construction as the separately proved
alias-robust peak-one optimum, but that optimality is not needed
for this upper bound. For every m, f(m)<= m*2^(m-1), which yields
the simple exponential upper bound.

## Polynomial crossover derivation

Write t=n/s. The real lower bound implies

    2^t / t <= 2 e (1+B_n/n).

If B_n=O(n), the left side is unbounded as t tends to infinity,
so t=O(1). If log B_n / log n -> 1+lambda with lambda>0, first note
that t<=n, hence taking logs gives t=O(log n). Putting this back
into the displayed inequality gives
t <= (lambda+o(1)) log2 n, since log2 t=O(log log n).
That proves the sharp leading lower constant for s.

Conversely for any fixed 0<eta<lambda, choose
s=ceil(n/((lambda-eta) log2 n)) for sufficiently large n.
Then the simple constructive upper bound is
at most n 2^(n/s) <= n^(1+lambda-eta), eventually below B_n.
The limsup coefficient of s is at most 1/(lambda-eta);
let eta tend to zero. No monotonicity conjecture for finite
ratios n/s is involved.

## Context and exact replay

The elementary bounded-union set-basis abstraction is classical.
See [Füredi and Katona, 2-Bases of Quadruples](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/2bases-of-quadruples/753681C81DEA3E93244035924595ED3D),
and [Frein, Lévêque and Sebő, Generating All Sets With Bounded Unions](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/generating-all-sets-with-bounded-unions/0978B3363E223E29CF8704A185EDE55F).
The more restrictive *disjoint*-union generators of
[Ellis and Sudakov](https://arxiv.org/abs/1010.4877) do not directly
bound this possibly overlapping union architecture. The point
proved here is the compression from arbitrary-depth unary paid/free
graphs to bounded marker dictionaries and its matched dynamic
crossover. No priority is claimed. The theorem assumes neither any
quantum proof nor specific underlying KEM; it does not modify
[NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final), count
capsule/nonce/AAD/metadata bytes, or certify a real setup or erase
mechanism.

The control uses independently evaluated free-token paths and direct
full reachability on finite DAGs, exhaustive downward updates for
small balanced partitions, and exact integer bisection for the finite
binomial bound. These are controls, not end-to-end Lean or proof of
the analytic lemmas. Run with Node 24 using
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
