# Rigidity and stability of odd-cycle block fitting matrices

Let $n=2k+1\ge5$, let $\mathbb F$ be any field, and
let $M=(M_{ij})$ be a $d$-block fitting matrix for $C_n$:
$M_{ii}=I_d$, and $M_{ij}=0$ when $i\ne j$ are
nonadjacent. Indices are modulo $n$.
Write $r=\operatorname{rank}M=nd/2+\epsilon$.

**Theorem.** One can change row and column bases separately at
each vertex, preserving the identity diagonal blocks, so that
the bilinear form decomposes into:
* one standard edge piece of dimension $s_i$ for each edge
  $i,i+1$, with identity blocks between both local copies
  at both endpoints and zero at all other vertices;
* a residual fitting matrix with possibly unequal vertex block
  sizes $d_i'=d-s_{i-1}-s_i$.

The dimensions satisfy
$$
 s_i\ge d/2-3\epsilon,\qquad
 0\le d_i'\le6\epsilon,\qquad
 \operatorname{rank}M'=r-\sum_i s_i\le(3n+1)\epsilon .
$$
In particular at equality $r=nd/2$, necessarily $d$ is
even and every representation is, in such bases, the usual
edge-clique-cover representation, with $d/2$ copies per edge.
For $C_7$ the residual rank bound is $22\epsilon$.

The numerical equality $\mathcal H_f(C_n;\mathbb F)=n/2$
is **not new**: it is Proposition 4 of
[Bukh–Cox](https://arxiv.org/abs/1802.00476). Their Theorem 3
also gives multiplicativity, so for $C_7$ this method cannot
improve on the Lovász upper bound, even by taking powers.
The result here describes the geometry of exact and near
minimizers; it does not improve any Shannon-capacity bound.
No priority claim is made for the structural statement.

## Perfect local pairings and edge intersections

Choose a full rank factorization of $M$ through an
$r$-dimensional space $E$. Let $U_i\subseteq E$ be the
column space at vertex $i$ and $R_i\subseteq E^*$ the
row space there. These have dimension $d$ and their local
pairing $R_i\times U_i$ is perfect by $M_{ii}=I_d$.
Also $R_i(U_j)=0$ for nonadjacent distinct $i,j$.
The $U_i$ together span $E$, and the $R_i$ together
span $E^*$.

Put $W_i=U_i\cap U_{i+1}$, $V_i=R_i\cap R_{i+1}$ and
$e_i=\dim W_i, f_i=\dim V_i$. There are $k-1$
pairwise nonadjacent vertices nonadjacent to both endpoints
of edge $i,i+1$: choose every other vertex on the path
from $i+3$ to $i-2$ inside the cycle after removing those
endpoints and their outside neighbors. Their column spaces
form a direct sum with $U_i+U_{i+1}$: apply the row pairing
at each independent vertex to kill all other terms, using
the perfect local pairing to kill that term. Consequently
$$
 r\ge (2d-e_i)+(k-1)d=(k+1)d-e_i .
$$
The argument on the dual spaces gives the same inequality
with $f_i$. On the other hand $W_{i-1}\cap W_i=0$:
$U_{i-1}\cap U_{i+1}=0$ by annihilation and local
nondegeneracy at $i-1$. Both $W_{i-1},W_i$ lie in $U_i$,
so $e_{i-1}+e_i\le d$. Likewise $f_{i-1}+f_i\le d$.
These inequalities give $\epsilon\ge0$ and
$$
 d/2-\epsilon\le e_i,f_i\le d/2+\epsilon .
$$
The scalar lower bound is the Bukh–Cox obstruction. The
following steps use both sets of edge intersections together.

## Splitting off nondegenerate edge pieces

For $i\ne j$ we have $V_i(W_j)=0$: some endpoint of
edge $i$ and endpoint of edge $j$ are distinct and
nonadjacent in an induced cycle of length at least five.
An element of $V_i$ is in both endpoint row spaces, and
one of $W_j$ is in both endpoint column spaces, so use
the zero pairing for that nonedge.

Consider the edge pairing $V_i\times W_i$. Its column
radical lies inside
$U_i\cap\operatorname{Ann}(V_{i-1}+V_i)$, since
$V_{i-1}$ annihilates $W_i$. The displayed subspace
has dimension $d-f_{i-1}-f_i$ by perfect pairing at $i$.
In particular the radical has dimension at most $2\epsilon$.
Let $s_i$ be the rank of the edge pairing. Then
$$
 s_i\ge e_i-(d-f_{i-1}-f_i)\ge d/2-3\epsilon.
$$
The analogous argument with row and column exchanged also
gives $s_i\ge f_i-(d-e_{i-1}-e_i)$. These per-edge
inequalities are valid without assuming all edges have the
same overlap dimension.

Choose a paired nondegenerate minor: there exist
$E_i\subseteq W_i$ and $F_i\subseteq V_i$ of dimension
$s_i$ with perfect edge pairing, by ordinary rank
factorization of this restricted pairing. The cross-edge
annihilations make $E_\star=\bigoplus_i E_i$ and
$F_\star=\bigoplus_i F_i$ direct, and their pairing is
perfect. This gives the complementary global decomposition
$$
 E=E_\star\oplus\operatorname{Ann}(F_\star),\qquad
 E^*=F_\star\oplus\operatorname{Ann}(E_\star).
$$
The first projection has image $E_i$ in edge component
$i$ and depends only on the evaluation by $F_i$. For a
column in $U_j$, every $F_i$ with $j\notin\{i,i+1\}$
annihilates it, because a vertex other than the two endpoints
cannot be adjacent to both endpoints on the cycle. Hence the
projection of $U_j$ lives in $E_{j-1}+E_j\subseteq U_j$.
Dual reasoning shows that the row projection preserves $R_j$
and has image there in $F_{j-1}+F_j$. Thus the local column
and row spaces split compatibly at every vertex.

Choose common dual bases on each edge piece $E_i,F_i$;
reuse the same edge bases at both incident vertices. Choose
dual local bases on the residual spaces at each vertex; they
exist because the original local pairing was perfect and
the two pieces are mutually annihilating. These give the
claimed vertex-local matrix decomposition. It is a direct
bilinear sum; cross terms between different edge pieces and
between any edge and the residual vanish. Each edge piece
has rank $s_i$. The residual rows and columns span the
projected complementary global spaces, because the originals
span their whole global spaces and the projection preserves
each local space. Its rank is therefore exactly
$r-\sum_i s_i$, with diagonal identities and the original
nonedge zeros. Finally,
$$
 d_i'=d-s_{i-1}-s_i\le6\epsilon,\qquad
 r-\sum_i s_i\le nd/2+\epsilon-n(d/2-3\epsilon)
             =(3n+1)\epsilon.
$$
At $\epsilon=0$ the residual vanishes; all edge pieces
have dimension $d/2$. Conversely, for any even $d$,
take an independent $d/2$-dimensional space for each edge,
and choose the two incident edge spaces at each vertex.
This constructs an equality representation over every field.

## Replay scope

Run `python3 check.py` for exact finite-field examples.
The checker constructs equality and near-equality
representations, scrambles ambient bases and the dual bases
at each vertex, recomputes both intersection spaces by
nullspaces, and independently checks simultaneous edge
splitting and ranks. These tests are not a formal proof of
the general identities. The proof above is ordinary exact
linear algebra, not Lean-verified.
