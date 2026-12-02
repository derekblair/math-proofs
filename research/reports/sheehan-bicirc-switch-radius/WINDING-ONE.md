# Exact distance and component distribution at winding one

This extends the [switch-radius result](README.md) for the bipartite
quartic circulant on 2m vertices, m≥4. The reference Hamilton cycle C
uses offset −1 and offset 0. In any winding-one exchange, write k for
the number of replaced edges and t for the number of deleted offset
−1 edges. The simultaneous distribution is:

**D(m,k,t) = (m/k) × binom(k,t) × binom(k,m−k−t)**

Here 1≤k≤m, 0≤t≤k, and a binomial outside its usual range is zero.
Every factor with those parameters has t connected components if
t>0, and gcd(k,2) components if t=0. This is an exact count of edge
sets, not orientations or marked tours.

## Proof by rooting at a changed left index

By the winding-one proof, the directed difference is one simple
alternating circuit. Choose one of its k left vertices as a root.
From that labelled left index the circuit is uniquely specified by
the ordered sequences of k red and k blue offsets. There must be
exactly t negative red offsets. If u blue offsets are equal to two,
then the distance advanced in one full turn is k+t+u=m, so
u=m−k−t. The choice of root gives m possibilities, the choice of
negative red offsets gives binom(k,t), and the choice of blue
twos gives binom(k,m−k−t).

Conversely every such choice is valid. The consecutive advances
lie in {1,2,3}, and their total is m, so the k left indices are
distinct modulo m. The right indices are each just after their
current left index and no later than the next one, in pairwise
disjoint intervals before wrapping. Hence each directed sequence
constructs a simple alternating exchange preserving degree two.
Reading the difference back from the marked left index recovers
the sequences, including their index order. Removing the root
counts every edge set exactly k times, even for periodic
offset sequences, because its k possible roots are distinct
labelled vertices. The component count is exactly the gap
contraction calculation in the [radius proof](README.md).

## Sharp equality counts

If k=floor(m/2), no higher winding is possible, since 3k<2m.
The component criterion gives an exact count of the closest
alternative Hamilton cycles:

- **Odd m:** exactly **m**. One negative red cut and all blue twos
  are forced; no all-zero-red exchange can attain the distance.
- **Even m:** exactly **m·(m/2) + 2·[m ≡ 2 (mod 4)]**. The main term
  has one negative red cut and exactly one blue one. An
  additional pair consists of all-zero-red / all-blue-two
  exchanges, which are connected precisely when k is odd.

Likewise at k=ceil(m/3) no higher winding is possible (3k≤m+2<2m).
Summing D(m,k,t) over t and applying Vandermonde gives an exact
count (m/k)·binom(2k,m−k) of closest different spanning 2-factors.

## Closed form for all winding-one Hamilton cycles

Let F_m and L_m be the Fibonacci and Lucas numbers with
F_0=0, F_1=1 and L_0=2, L_1=1. Let T_m=2 when 3 divides m and
T_m=−1 otherwise. The winding-one Hamilton cycle count is

**m·F_m + (L_m−T_m)/2.**

For one negative cut, root at its unique labelled left
vertex. The k blue offsets form a composition of m−1 with
parts one and two. There are F_m such compositions and
m locations of the negative cut.

With no negative cuts, blue offsets form a monomer-dimer
tiling of the labelled cycle of m indices. The contracted
graph is connected if and only if the number of tiles is
odd. Put weight x on a tile. The transfer matrix
`[[x,x],[1,0]]` records whether the next vertex is available
or is the forced completion of a dimer; its trace at power m
gives the cyclic tiling polynomial, not a rooted overcount,
because the vertex labels specify the first matrix step.
At x=1 its trace is L_m from the characteristic polynomial
X²−X−1. At x=−1 it is T_m from X²+X+1 and initial values
2,−1. The odd part is (L_m−T_m)/2.

## Verification and scope

The independent left-vertex degree enumeration checks all
83,216 winding-one factors of orders 8 through 28 against the
full parameter table, including degrees and connected components.
It also checks the closed form and sharp Hamilton equality counts
through m=69. Lean checks the signed-trace periodicity, exact
closed form, and the odd-part extraction, while the graph
bijection above and trace interpretation are written proofs.
This count is for winding one, not all Hamilton cycles and
not a claim about unrestricted Sheehan. The graph family
itself is classical; see the [2011 competition editorial
on total counts](https://bubblecup.org/Content/Media/Booklet2011.pdf),
which describes a step-graph transfer for the unrefined total.
The underlying transfer technique appears in [Golin and Leung,
Unhooking Circulant Graphs](https://repository.hkust.edu.hk/ir/Record/1783.1-21434).
