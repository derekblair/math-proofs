# Density limits for independent closed domination at high girth

Fix g≥3. For every sufficiently large n there is a simple quartic
graph on n vertices, of girth at least g and formed by two spanning
cycles R and B, on which every red-independent, closed-blue-dominating
set S has

    0.3626 n < |S| < 0.4722 n.

This statement does not ensure a feasible set exists. Separately,
there are graphs with a **known attained** minimum |S| equal to
n/3+n/L, for certain explicitly given L and arbitrarily large girth.
Those graphs have a displayed Hamilton cycle R but the blue complement
need only be a 2-factor, not one cycle. Both statements concern closed
domination and neither settles [Goedgebeur et al., Question 3](https://arxiv.org/html/2211.08105#S4).

## First-moment bounds

Fix B as a spanning cycle and take R uniformly among Hamilton cycles.
A blue closed-dominating k-subset has gaps of 0, 1 or 2 unchosen labels
between successive selected vertices. Conversely these gap conditions
suffice. Counting with a distinguished selected vertex gives

    B(n,k) = (n/k) [x^(n−k)] (1+x+x²)^k.

For red independence every gap instead has at least one unchosen
vertex. The number of red independent k-sets is
n/(n−k) times binom(n−k,k). Hence a fixed k-set is independent in
random R with probability

    P(n,k) = n/(n−k) * binom(n−k,k) / binom(n,k).

The two conditions force k/n in [1/3,1/2]. At any degree tilt t>0,
nonnegative coefficients bound B(n,k) by a polynomial factor times
(1+t+t²)^k t^(k−n). Elementary Stirling bounds, uniform also when
n−2k is zero, give expected count at density p=k/n at most
poly(n) exp(n F_t(p)), where A=t(1+t+t²) and

    F_t(p) = p ln A − ln t + 2(1−p) ln(1−p) − (1−2p) ln(1−2p).

At p=1/2 use the continuous convention 0 ln 0=0. The derivative on
the interior is ln(A[(1−2p)/(1−p)]²), decreasing in p.
At the lower tail use t=14/3 and the endpoint p=1813/5000; the
derivative is positive there and thus throughout that lower tail.
At the upper tail use t=6/5 and p=2361/5000; the derivative is
negative there and thus throughout that upper tail. Both endpoint
values are strictly negative. For p=a/d and t=s/u, the exact sign
condition after exponentiation and clearing denominators is

    [s(s²+su+u²)]^a (d−a)^(2(d−a)) u^d
       < s^d (d−2a)^(d−2a) d^d u^(3a).

Lean checks these inequalities and the endpoint derivative signs.
Summing over n+1 sizes leaves an exponentially small tail expectation.

This first moment cannot by itself disprove existence. At density
2/5, the blue gap frequency vector (1/8,1/4,5/8) supplies
exponentially many blue choices. For n=20m and k=8m use m,2m,5m
gaps of lengths 0,1,2; the exponential factor per m from the exact
blue multinomial and red probability is
8^8 × 12^24 / (2^2 × 5^5 × 4^4 × 20^20)>1, again checked in Lean.

## Raising girth without losing the bounds

In the random red-with-fixed-blue model the expected number of
short cycles (including length-two color-parallel cycles) is
bounded by a constant depending only on g. A mixed cycle of fixed
length with r red edges has O_g(n^r) blue-respecting embeddings:
after removing the r red edges there are r blue path blocks,
allowing isolated vertices. A fixed embedding's red edges form
disjoint path blocks, and contracting them in a uniform red cyclic
permutation costs probability O_g(n^(−r)). Neither one-color
Hamilton cycle has bounded length. Markov's inequality gives
probability at least one half of at most M(g) bad cycles.

Now use the [distance-based switch](../quartic-total-domination/TOTAL-VS-CLOSED.md)
on red while keeping B fixed. This removes a shortest bad cycle
without adding any that short. Every new bad cycle contains an
inserted edge, so a degree-four path count bounds the number added
by C(g), independently of n. With weights (C(g)+1)^(g−1−l) on
length-l bad cycles, each move decreases the weighted count by
at least one. Thus a graph with at most M(g) initial bad cycles
requires at most T(g) red switches, a constant for fixed g.

For any specified S of size k, if at most R=2T(g) of the old red
edges had both ends in S, deleting at most R vertices gives an
independent subset; delete more to get size exactly k−R.
The probability of this property is at most n^R P(n,k−R) by
a union bound. In the nonzero range the exact successive ratio is

    P(n,k+1)/P(n,k)
      = ((n−2k)(n−2k−1))/((n−k)(n−k−1)) ≥ 1/n².

Thus this relaxed expectation is at most a fixed polynomial factor
times the former exponentially small tail. Choose an initial graph
satisfying the relaxed tail exclusion as well as the bounded number
of bad cycles. After repair the blue neighborhoods are unchanged;
an independent set in the new R can violate at most 2T(g) old
red constraints. So the same tail exclusion holds in the final
simple graph of girth at least g.

## A constructive attained minimum

Let h be any multiple of six with h≥g+2 and let L=6h+6. Take m
blue cycles of length L, with local vertex numbers 0,…,L−1.
In each one protect the following red edges:

    (0,h), (2h+4,3h+4), (4h+2,5h+2).

A size-L/3 closed blue dominator has all gaps exactly three steps,
so must be one of three residue classes modulo three. Each class
contains both ends of one protected red edge and cannot be red
independent. Thus each component needs at least L/3+1 selections.

For attainment, take in every component the zero residues except
0, and add 1 and L−1. This dominates its blue cycle and avoids
selecting both ends of a protected pair. Contract each protected
edge to one block; each selected block contains exactly one selected
vertex. There are enough unselected blocks to separate all the
selected blocks in a red cyclic order, because L−3≥2(L/3+1).
Expanding the protected edges gives a red Hamilton cycle independent
on the planted set, of size m(L/3+1).

The blue paths between successive protected endpoints in any cycle
have length at least g. No short cycle lies in the fixed blue edges
and protected red matching alone. In a shortest bad cycle select an
unprotected red edge ab and switch with a distant unprotected
oriented red edge cd. At most one of a,b is planted. Of all cd,
at most |S| can make either added edge ac or bd have both endpoints
in S. Exclude these, the protected edges, and edges that are too close
to a,b. For sufficiently large m,
n−|S|−3m exceeds the distance exclusion constant, so the switch
exists. It preserves the planted independence and the lower bound
while raising the girth. The resulting minimum is exactly n/3+n/L.

## Reproducibility

[Lean](ClosedDensity.lean) verifies the rational endpoint tests and
a positive interior rate using exact integer arithmetic, the
successive-ratio bound, the tight gap lemma and block budget.
The continuous estimates and graph constructions are written,
not fully formalized. The [independent replay](verify-closed-density.py)
checks 262,136 literal subsets and builds exact examples of girth
4, 5, and 6 with attained minima 105, 270, and 594. No priority
claim is made.
