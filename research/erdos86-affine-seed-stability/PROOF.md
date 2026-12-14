# Extending affine odd-square seeds in the hypercube

This is a restriction on constructions for
[Erdős #86](https://www.erdosproblems.com/86), not a new universal
upper bound on \(\operatorname{ex}(Q_n,C_4)\). The problem asks whether
the unrestricted asymptotic edge density is \(1/2\).
[Zhou et al., arXiv:2611.27284v2](https://arxiv.org/abs/2611.27284v2)
give a computer-assisted unrestricted upper bound below \(0.59088405\).
[Minamoto's odd-square work](https://arxiv.org/abs/2603.29127)
and the fully frustrated hypercube concern the larger class of
graphs whose squares all contain an odd number of selected edges.
Here the parity rule is specifically *affine in the vertex bits*.
No priority or Lean claim.

Let \(x\in\mathbb F_2^n\). An affine seed \(S\) retains the edge in
direction \(i\) at \(x\) iff
\[
 f_i(x)=b_i+\sum_{j\ne i} a_{ij}x_j=1
 \quad\text{in }\mathbb F_2,
 \qquad a_{ij}+a_{ji}=1 \quad(i\ne j).
\]
The diagonal \(a_{ii}=0\) makes the rule well-defined on undirected
edges. The last condition is equivalent to an odd number of seed
edges on every square: the parity contribution is exactly
\(a_{ij}+a_{ji}\). Thus \(a_{ij}=1\) describes a tournament.
For a \(C_4\)-free graph \(G\subseteq Q_n\), let \(R=|E(S)\setminus
E(G)|\), \(m=2^{n-1}\), \(\delta=R/(nm)\), and
\(\rho(G)=|E(G)|/(nm)\).

**Theorem 1 (stability under deletions and arbitrary additions).**
For every such seed and every square-free \(G\),
\[
  \rho(G) \le \tfrac12-\delta+\frac{67}{n}
                  +\sqrt{32\delta}.
\]
In particular a square-free supergraph of an affine odd-square
seed can improve on half density only by \(O(1/n)\). More generally
a sequence achieving density \(1/2+\varepsilon\) for fixed
\(\varepsilon>0\) must delete a positive fraction of the edges
of *every* such seed, not just add edges to it. The theorem does
not constrain arbitrary nonlinear odd-square seeds in this way.

### Proof of Theorem 1

Let \(O_i=\{j:a_{ij}=1\}\) and \(d_i=|O_i|\).
An initially missing \(i\)-edge at \(x\) is the sole absent edge
of its \((i,j)\)-square exactly when \(j\in O_i\) and \(f_j(x)=1\):
the opposite \(i\)-edge flips to present, and the two \(j\)-edges
agree. If \(j\notin O_i\), the opposite \(i\)-edge is also absent.
Write \(k_i(x)\) for the number of these blocking squares.
Its distribution over the \(m\) possible \(i\)-edges is obtained
by counting the ones of the affine vector
\((f_j(x):j\in O_i)\), with \(x_i=0\).
Each listed \(f_j\) is independent of \(x_i\).

Among columns indexed by \(O_i\), the coefficient matrix is the
adjacency \(B\) of the induced tournament, over \(\mathbb F_2\).
It satisfies \(B+B^\mathsf T=J+I\), whose rank is at least
\(d_i-1\). Hence the rank of the full affine map is at least
\((d_i-1)/2\). Its output is uniform on an affine subspace.
The proportion of its outputs with at most \(d_i/16\) ones is
at most
\[
  2^{-(d_i-1)/2}\sum_{k\le d_i/16}\binom{d_i}{k}
       \le 2\,2^{-d_i/8}.
\]
For the last bound, weight the binomial expansion by \(1/16\):
the small-weight sum is at most
\(16^{d_i/16}(17/16)^{d_i}\le2^{3d_i/8}\),
using \((17/16)^8<2\).
This gives an upper bound even when some counted \(i\)-edges
were originally present.

The \(k\)-th smallest outdegree is at least \((k-1)/2\), since
the first \(k\) vertices already contribute \(\binom k2\) arcs
among themselves. Thus the total number of initially missing
edges with \(k_i(x)\le d_i/16\), summed over the directions,
is at most \(64m\): sum the geometric progression with ratio
\(2^{-1/16}\le31/32\).
Call all other missing edges hard. Let \(A_i\) count hard
edges of direction \(i\) that are present in \(G\).
Every blocking square for an added edge requires the removal
of at least one of its three seed edges. Each such square has
a unique missing seed edge; it has not been counted for any
other addition. A removed edge belongs to only \(n-1\) squares.
Therefore
\[
     \sum_i d_i A_i \le 16R(n-1).
\]
Write \(X=\sum_i A_i/m\) and \(k=\lfloor X\rfloor\).
Since each \(A_i/m\) is between zero and one, the minimum
possible weighted sum for this mass fills the lowest
outdegrees first. Even just the first \(k\) degrees
have total at least \(\binom{k}{2}\). It follows that
\[
       X < k+1 \le 2+\sqrt{32R(n-1)/m}.
\]
There is at most one all-zero row of the tournament, so the
seed has at most \((n+1)m/2\) edges. Subtract its \(R\) deletions
and add the two bounds for new edges. Divide by \(nm\) and use
\((n-1)/n\le1\), which proves the stated inequality.

## Exact extension optimum for the transitive seed

**Theorem 2.** Let the tournament be transitive and take the
largest \(C_4\)-free supergraph over all affine constants.
The number of edges in it is exactly
\[
      (n-1)2^{n-2} + \left\lfloor 2^{n+1}/3\right\rfloor
      \qquad(n\ge2).
\]
Thus this particular affine-seed extension strategy has
density \(1/2+5/(6n)+O(1/(n2^n))\), still of order \(1/n\)
above half. It is not the optimal unrestricted construction.

Order the coordinates so \(a_{ij}=1\) exactly when \(i<j\).
If the last direction is all present, its squares immediately
block every missing lower-direction edge, and the seed has
\((n+1)m/2\) edges. Otherwise the last direction is all absent.
Translation normalizes the earlier affine constants to zero:
the nonzero map on coordinates \(x_2,\ldots,x_n\) is triangular
and invertible. Then \(f_i(x)\) is the suffix parity
\(\sum_{j>i}x_j\). A missing \(i\)-edge is individually
addable precisely when *all* bits above \(i\) are zero.
Indeed \(f_i,\ldots,f_n\) all being zero is equivalent to this
condition by consecutive differences. Identify vertices with
bit sets. The candidate edges are the rooted binomial tree
connecting each nonzero vertex to the vertex obtained by
deleting its largest bit.

Let \(a_n\) be the maximum number of compatible added edges
in this tree. A set of choices in dimension \(n\) consists
of a compatible lower tree subforest \(A\) in dimension
\(n-1\), plus some of the new top-direction edges (each leads
to a separate leaf). Let \(B\) be the set of lower vertices
where those leaves are attached. Compatibility is exactly
that \(B\) is independent in \(A\): a newly complete square
using top direction has its three missing seed edges equal
to one selected lower edge and the two top leaves at its
endpoints. All squares on old coordinates are already dealt
with in \(A\); a top-translated lower face contains no new
lower-direction edges, since their higher bits would not all
be zero.

For a graph \(A\) on the \(2^{n-1}\) lower vertices, write
\(\nu(A)\) for maximum matching size, and define \(b_n\) to be
the maximum of \(|A|-\nu(A)\) over compatible dimension-\(n\)
tree subforests. By König's theorem for bipartite graphs,
the maximum independent \(B\) has size \(2^{n-1}-\nu(A)\).
Therefore
\[
                 a_n=2^{n-1}+b_{n-1}.
\]
In an extension by leaves at \(B\), the matching size is
\(|B|+\nu(A-B)\): some maximum matching uses all attached
leaves, replacing a corresponding matched interior edge
when necessary. Thus the extension's edge count minus
matching size equals \(|A|-\nu(A-B)\le |A|\).
Equality is available by choosing either side of a
bipartition for \(B\), since \(A-B\) then has no edges.
It follows that \(b_n=a_{n-1}\). Together with \(a_0=0,a_1=1\),
we get \(a_n=2^{n-1}+a_{n-2}=\lfloor 2^{n+1}/3\rfloor\).
For \(n\ge2\) this produces at least as many edges as
the case with last direction all present, proving the formula.

## The alternating-layer seed has a sharper edit bound

There is a complementary affine construction not covered by
Theorem 1: retain every edge from Hamming level \(k\) to \(k+1\)
with \(k\) of one fixed parity. For \(n\ge2\) exactly half the
cube edges are retained, by the alternating sum of
\(n\binom{n-1}{k}\). Each square uses two successive transitions,
one retained and one discarded.

**Theorem 3.** For this seed and the same definitions of \(R\)
and \(\delta\),
\[
       \rho(G)\le \tfrac12-\delta+\frac1n+\sqrt{2\delta}.
\]
Without deletions, the exact maximum number of additions is
\(\sum_{k\text{ discarded}}\min\{\binom n k,\binom n{k+1}\}\).

Indeed any two added edges with the same endpoint are in a
unique square with two seed edges: the other vertex is the
intersection of the two smaller sets or union of the two
larger sets as applicable. Each vertex is incident to at most
one discarded transition. Consequently all such pairs count
distinct squares, and each requires at least one deleted
seed edge. If \(A\) is the number of additions and \(a_v\)
their degree at vertex \(v\), then
\[
       R(n-1)\ge\sum_v\binom{a_v}2
                    \ge 2A^2/2^n-A .
\]
Solving this quadratic gives \(A\le 2^n/2+
\sqrt{R(n-1)2^n/2}\), and division by \(n2^{n-1}\)
gives the stated density bound. If \(R=0\), the added edges
must form a matching in each discarded transition. Conversely
such matchings suffice, because the two absent edges of a
square share an endpoint. The complete incidence graph
between levels \(k\) and \(k+1\) is biregular, so Hall's
theorem saturates its smaller side. These matchings do not
interfere across discarded transitions, proving the exact
formula.

## Block-affine seeds mixing the two constructions

Partition the directions into blocks. Within each block set
\(a_{ij}=a_{ji}=1\) for distinct directions. Orient pairs
of blocks by a tournament and use that direction uniformly between
blocks, with arbitrary affine constants \(b_i\). Squares within a
block have two seed edges; squares between blocks have odd parity,
so the seed is square-free. The all-singletons and one-block models
recover the two preceding mechanisms.

**Theorem 4.** With no deletions, every square-free supergraph
of such a seed has density at most \(1/2+11/n\), irrespective of
the number or sizes of the blocks. With arbitrary additions and
deletions, its density is at most \(1/2+O(\delta^{1/3}+n^{-1/2})\).
In particular, deleting a vanishing fraction of a block-affine
seed is insufficient to reach density bounded away from one half.

For a block \(I\), use one representative direction from each
out-neighbor block of the block tournament, whose outdegree is
\(d_I\). A vertex incident to any added edge in \(I\) must have
all these representatives absent if there are no deletions.
The matrix of their predicates on their own chosen bits is a
\(d_I\)-vertex tournament matrix, so this happens on at most
\(2^{-\lfloor d_I/2\rfloor}\) of vertices. In addition at most
one added \(I\)-edge can meet a vertex: two such edges would
already close a square with two opposite seed edges, exactly
as in the layer seed argument. Hence additions in \(I\) number
at most \(m\,2^{-\lfloor d_I/2\rfloor}\). After sorting the
block outdegrees, sum the geometric progression with ratio
\(2^{-1/4}<6/7\) to get fewer than \(10m\) additions in total.
The seed itself has at most \((n+1)m/2\) edges: only a singleton
sink block can contribute an all-zero row. This proves the
no-deletions case.

Allow deletions, and fix a cutoff \(K\ge1\). For a block of
size \(b_I>K\), use the layer argument separately on the \(I\)
directions, with \(R_I\) deletions in that block and the
full vertex count \(N=2^n\). It bounds additions by
\(N/2+\sqrt{N b_I R_I/2}\), because each deleted edge lies
in at most \(b_I-1\) internal squares. Sum over at most \(n/K\)
large blocks and use Cauchy–Schwarz on the square-root term.
The contribution divided by \(nm\) is at most \(1/K+\sqrt\delta\).

For each direction in a block of size at most \(K\),
use its representative blocking squares. The same affine
rank/low-weight argument from Theorem 1 bounds easy additions
by \(64Km\) across all those blocks. For its hard additions
\(A_I\), charging distinct squares to removed seed edges gives
\(\sum d_I A_I\le16R(n-1)\). Now \(A_I\le Km\), so the lower
bound on sorted outdegrees, with mass \(X=\sum A_I/(Km)\),
bounds hard additions by \(Km(2+\sqrt{32R(n-1)/(Km)})\).
Combining these estimates proves the explicit bound
\[
 \rho(G)\le \tfrac12-\delta
      +\frac{66K+1/2}{n}+\frac1K+\sqrt{\delta}
      +\sqrt{32K\delta}.
\]
Take \(K\) to be the integer part of
\(\min(\delta^{-1/3},\sqrt n)\), at least one, for \(\delta>0\).
The resulting rate is as claimed. This argument does not
classify arbitrary affine seeds or arbitrary near-extremal
cube subgraphs.

## Every square-free affine seed, without deletions

The block hypothesis can be dropped at logarithmic cost for
supergraphs alone. Let \(S\) be any square-free seed given by
one affine Boolean function \(f_i\) per direction, each
independent of bit \(i\). Do not require odd squares or a
block relation. Let \(k_0\) count its identically zero
directions. Then every square-free supergraph obeys
\[
       \rho(G)\le
       \frac12+\frac{k_0}{2n}
          +\frac{4\log_2 n+11}{n}.
\]
Thus if only \(o(n)\) directions of the starting seed
are identically empty, arbitrary additions still cannot
give an asymptotic constant surplus above one half.

For two nonconstant directions with \(a_{ij}=a_{ji}=0\),
their functions are constant around their shared squares.
Since each is one on exactly half the vertices, absence of
a square forces them to be complements. They are never
both initially absent at a vertex. For \(a_{ij}=a_{ji}=1\),
two initially missing edges meeting at a vertex have
both opposite edges present, so adding both is forbidden.
It follows that, at any vertex \(x\), the newly added
nonconstant directions form a tournament, with an arc
\(i\to j\) just when \(a_{ij}=1,a_{ji}=0\).

For each nonconstant direction \(i\), fix a largest
subset \(J_i\) of its asymmetric out-neighbors whose
pairs are all asymmetric, and let \(s_i=|J_i|\).
If the edge in direction \(i\) is added at \(x\), then
every \(j\in J_i\) has \(f_j(x)=0\), or else a square
would close with three seed edges. On the columns indexed
by \(J_i\) those forms contain a tournament adjacency
matrix. Its rank is at least \((s_i-1)/2\) as before.
Thus the fraction of vertices admitting such an addition
in direction \(i\) is at most \(2^{-(s_i-1)/2}\).

If some vertex has at least \(k\) added nonconstant
directions, their induced tournament has a vertex \(i\)
with at least \((k-1)/2\) out-neighbors in that set.
Those out-neighbors are themselves all pairwise asymmetric,
so the *fixed* maximum set \(J_i\) has size at least
\((k-1)/2\). By the preceding vertex fraction and a
union bound over all \(i\), the tail probability for the
added nonconstant degree of a uniform vertex is at most
\(\min(1,n\,2^{-(k-3)/4})\).
Summing this tail, splitting at
\(\lceil4\log_2 n+3\rceil\), gives mean at most
\(4\log_2 n+10\). Finally at most one direction can be
identically one, since two such directions immediately
give a square. The nonconstant seed directions give
one-half each, and filling every zero direction can add
at most \(k_0m\) edges. These observations and the
mean-degree bound prove the result. No edit-stability
rate is asserted here outside the previous seed families.

## Exact controls

The standard-library replay calculates the seed square parity,
blocking counts, charge inequality, and candidate tree directly.
It checks random edit trajectories and uses literal subset
enumeration for the small transitive optima, then constructs
compatible optimal extensions in larger dimensions.

## Arbitrary affine seeds are stable under deletions as well

The preceding unrestricted-affine statement needs no block
assumption even when edges are deleted. Here the argument uses
pairwise independence, not the out-clique union bound.

**Theorem 6.** Let \(S\) be any square-free affine seed as in
the previous section, with \(k_0\) identically empty directions.
For any square-free \(G\subseteq Q_n\) and any integer \(K\ge1\),
\[
  \rho(G)\le
  \frac12+\frac{k_0+1}{2n}-\delta+\sqrt{\delta}
              +\frac{2K+1}{n}+\frac{4(1+\delta(n-1))}{K}.
\]
In particular \(K=\lceil\sqrt{n+\delta n^2}\rceil\) gives
\[
  \rho(G)\le\frac12+\frac{k_0}{2n}-\delta
                      +7\sqrt{\delta+1/n}+\frac4n .
\]
Thus a near-half affine starting graph with \(o(n)\) empty
directions cannot be edited to a constant surplus by deleting
a vanishing fraction of ambient edges, even with arbitrary
additions and without the block restriction.

### Proof

Ignore additions in the constant directions initially: the
\(k_0\) empty directions can contribute at most \(k_0m\) added
edges. As before, the seed has at most \((n-k_0+1)m/2\) edges,
because two identically full directions would make a square.

For a nonconstant direction \(i\), let \(O_i\) consist of nonconstant
directions \(j\) with \(a_{ij}=1,a_{ji}=0\), and put \(d_i=|O_i|\).
For a uniformly chosen representative \(x_i=0\), let
\(Y_i(x)=\sum_{j\in O_i} f_j(x)\), an ordinary integer sum.
Its mean is \(d_i/2\). Every summand has variance \(1/4\).
Two distinct nonzero coefficient rows of \(f_j,f_k\) are
independent over \(\mathbb F_2\), also on \(x_i=0\) because
both have coefficient zero there. So their covariance is zero.
If their coefficient rows coincide, then \(a_{jk}=a_{kj}=0\)
by the diagonal origin of the two entries. Square-freeness
requires their nonconstant predicates to be complements,
so their covariance is \(-1/4\), not positive.
Therefore \(\mathrm{Var}(Y_i)\le d_i/4\), and
\(\Pr[Y_i\le d_i/4]\le4/d_i\) when \(d_i>0\).

For directions with \(d_i\ge K\), at most \(4m/K\) possible
edges per direction lie in that lower tail. Every other
added \(i\)-edge closes more than \(K/4\) old blocking squares
unless an old edge is deleted. Each such square has a unique
added edge, and each deletion affects at most \(n-1\) squares.
The combined contribution of these two types of high-degree
additions, as a fraction of ambient edges, is at most
\(4/K+4\delta(n-1)/K\).

At a vertex \(v\), write \(l_v\) for the number of added
nonconstant directions with \(d_i<K\). No pair among them
has \(a_{ij}=a_{ji}=0\), as the two nonconstant predicates
would be complementary. At most \(Kl_v\) pairs are asymmetric,
since each chosen direction has fewer than \(K\) asymmetric
out-neighbors globally. All remaining pairs have
\(a_{ij}=a_{ji}=1\). Such a pair at \(v\) uses the two
initially missing edges of a square (the other two edges
are in the seed). Thus at least
\(\binom{l_v}2-Kl_v\) distinct squares require a deletion.
Every such square is counted at its unique endpoint of the
two added edges. Write \(L\) for the total low-direction
addition count and \(N=2^n\). Summing the charge and using
Cauchy--Schwarz gives
\[
 R(n-1)\ge\sum_v\bigl(\tbinom{l_v}2-Kl_v\bigr)
             \ge \frac{2L^2}{N}-(2K+1)L ,
\]
using \(\sum_v l_v=2L\). Solving the quadratic gives
\(L/(nm)\le(2K+1)/n+\sqrt\delta\). Add the high-direction
and empty-direction bounds to the seed, subtract the deletions,
and minimize crudely using the displayed \(K\). This proves
both bounds. The sharper no-deletions logarithmic estimate
in the preceding section remains useful at very small \(\delta\).

## Quadratic Boolean edge rules cannot give constant surplus

The following passes from affine to arbitrary functions of
finitely many parities, and from there to arbitrary quadratic
Boolean edge predicates over \(\mathbb F_2\). Degree is over
\(\mathbb F_2\), not real Fourier degree.

**Theorem 7.** Suppose every direction of a square-free subgraph
of \(Q_n\) retains edges by a Boolean function of at most \(r\)
linear forms of the vertex bits. Then its edge density is at most
\(1/2+C_r/n\), with \(C_r\) independent of \(n\). In particular,
a sequence of square-free graphs defined by *quadratic Boolean
predicates* in each direction has limsup density at most \(1/2\),
even if the ranks of the quadratic forms are not bounded.

### Bounded linear forms

Write the predicate in direction \(i\) as \(g_i(L_i x)\),
where \(L_i\) is onto \(\mathbb F_2^s\) for some \(s\le r\).
We can require \(L_i e_i=0\): first evaluate only at the
representative with bit \(i\) zero, then identify the image
of that linear map with its actual rank space. Call a
direction dense if it retains strictly more than half its
edges. For fixed \(s\) there are only \(2^{2^s}\) functions
\(g_i\). Among any sufficient number of dense directions of
the same rank and with the same \(g\), color the ordered
index pair \(i<j\) by \((L_i e_j,L_j e_i)\).
Finite multicolor Ramsey yields an index set \(I\) of size
\(2^{2s}+3\) with common pair label \((a,b)\), as there
are at most \(2^{2s}\) labels. We will show that such an
\(I\) forces a square, yielding a bound independent of \(n\)
on all dense directions.

Let \(U=\operatorname{span}\{a,b\}\). Every column indexed by
\(I\) lies in \(U\) for each of its directions in \(I\).
For a uniform outside assignment \(z\), supported on the
complement of \(I\), \([L_i z]\) is uniform on
\(\mathbb F_2^s/U\): surjectivity of \(L_i\) still holds
after passing to the quotient and dropping the inside columns.
Some coset has \(g=1\) on more than half its points,
because the total density of \(g\) is above one half.
There is therefore an outside assignment with more than
\(2^s\) of the interior indices of \(I\) (excluding its two
extremes) lying on \(g\)-dense cosets. Indeed the expected
number is at least \((|I|-2)/2^s>2^s\).
Pick two of these indices \(i<j\) on the *same* dense coset.

Changing bits in \(I\) allows independent shifts by \(U\)
in the two states \((L_i x,L_j x)\). In fact the columns at
\(i,j\) give \((0,b),(a,0)\), and the two extremes of \(I\)
give \((b,b),(a,a)\). Together they span \(U\times U\), even
if the two shifts are equal or one is zero. In the common
dense coset there is a state \(u\) with \(g(u)=g(u+a)=1\),
because two translates of a more-than-half set intersect.
Similarly there is \(v\) with \(g(v)=g(v+b)=1\).
Choose the internal bits to realize simultaneously \(u,v\).
The square on directions \(i,j\) at this vertex now has all
four edges, a contradiction.

Summing the finite Ramsey bounds over \(s\le r\) and over
the functions \(g\) bounds the number of dense directions
by \(C_r\). All other directions have density at most one
half; averaging over directions proves the result. The
proof is constructive at fixed \(r\): after finding the
homogeneous group, one can enumerate pairs and dense
cosets and solve the outside and inside constraints by
linear algebra, rather than enumerate outside assignments.

### Quadratic predicates

For a quadratic \(q\) on \(\mathbb F_2^n\), let \(B_q\)
be its alternating polar bilinear form of rank \(d\).
Writing \(\mu=\mathbb E_x(-1)^{q(x)}\) and squaring with
the change of variables \((x,y)=(x,x+h)\) gives
\[
        |\mu|^2
        =\mathbb E_h\bigl[(-1)^{q(h)-q(0)}
                     \mathbf1_{h\in\operatorname{rad} B_q}\bigr]
        \le 2^{-d}.
\]
Here the average of a nontrivial linear character in \(x\)
is zero. On the radical, \(q-q(0)\) is linear; subtract a
linear extension of it to factor the remaining quadratic
through the quotient by the radical. Thus \(q\) is a
function of at most \(d+1\) linear forms. A quadratic
edge predicate of density at least \(1/2+\eta\) has
\(|\mu|\ge2\eta\), hence \(d\le 2\log_2(1/(2\eta))\).
For each fixed \(\eta>0\), the preceding bounded-linear-form
argument bounds the number of these directions by a
constant depending only on \(\eta\) (it only uses the
predicates of the selected directions). The total density
is at most \(1/2+\eta+O_\eta(1/n)\). Let \(\eta\) tend to
zero after \(n\) tends to infinity.

This result is a restriction on the algebraic complexity
of a prospective constant-surplus construction. It is not
an unrestricted upper bound or a proof of Erdős #86.

### Quantitative and approximate versions

The elementary greedy multicolor Ramsey bound
\(R_c(M)\le c^{c(M-1)+2}\) for \(c\ge2\) suffices above:
successively choose a vertex and retain neighbors of one color
until \(c(M-1)+1\) such vertices have been chosen.
Consequently \(C_r\le 2^{O(r2^{4r})}\). Taking
\(\eta=(\log n)^{-1/10}\) in the quadratic argument gives
\(r\le (1/5)\log_2\log n+O(1)\), whence \(C_r=n^{o(1)}\).
Thus the quadratic bound is, for example,
\(1/2+O((\log n)^{-1/10})\).

There is also a supersaturation variant, using the same proof
without assuming the parity-defined graph itself square-free.
For any homogeneous group \(I\) above, a uniform outside
assignment has more than \(2^s\) dense interior directions
with probability at least
\[
  \frac{2^{-s}}{2^{2s}+1}\ \ge\ 2^{-3s-1}.
\]
Indeed their expectation is at least \(2^s+2^{-s}\)
and their total number never exceeds \(2^{2s}+1\).
Allocate each such outside assignment to one pair sharing a
dense coset. Some fixed pair is selected with probability at
least \(2^{-3s-1}/\binom{|I|}{2}\). For that pair, uniform
inside bits give independent uniform shifts on \(U\times U\);
hence, in the selected outside assignments, at least one
sixteenth of the corresponding square faces are full. This
bound also holds when a shift is zero or the two shifts are
dependent, because \(\dim U\le2\). A uniform vertex counts
each face four times, so the vertex fraction is the same
as the face fraction.

Let \(K_r\) be a constant large enough that any \(K_r\) dense
directions contain a homogeneous group of the required size.
It depends only on \(r\). Let \(c_r>0\) be the minimum of the
above face-fraction bounds over ranks at most \(r\).
If a graph has \(m_0\ge K_r\) dense directions, every \(K_r\)-set
among them contains a pair with at least \(c_r2^{n-2}\)
full squares. Double counting gives at least
\(m_0(m_0-1)/(K_r(K_r-1))\) such direction pairs. Every deleted
edge destroys at most \(n-1\) squares, so obtaining any
square-free graph from it requires deleting at least
\[
    \frac{c_r\,2^{n-2}m_0(m_0-1)}
         {(n-1)K_r(K_r-1)}
\]
edges, even though other edges may also be added.

In particular, consider an arbitrary candidate square-free
sequence which differs by \(o(n2^{n-1})\) edges from a
sequence described by quadratic Boolean predicates. If it
has density at least \(1/2+\eta\) for any fixed \(\eta>0\)
infinitely often, the quadratic description has density
at least \(1/2+3\eta/4\) on a tail of that subsequence.
A positive fraction of its directions then have individual
density at least \(1/2+\eta/2\). By the quadratic bias lemma
these directions are functions of a bounded number \(r(\eta)\)
of linear forms. Apply the same supersaturation argument
to just these directions. It requires a positive fraction
of all edges to be deleted, contradicting the assumed
vanishing edit distance. Thus such approximable sequences
also have limsup density at most one half. This does not
assert that a general square-free graph admits a quadratic
approximation.
