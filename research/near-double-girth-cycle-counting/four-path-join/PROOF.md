# Exact cycle counting by a signed join of four paths

**Theorem.** Fix an integer maximum degree Δ≥3 and a fixed positive
slack ε. Let a simple undirected graph on n vertices be given by
ordinary adjacency lists with a promised lower bound g≥3 on its
girth; let 4≤h≤n be the target length. For fixed h/g and
h=O(log n), count its unoriented simple h-cycles deterministically
and exactly in soft-O((n(Δ−1)^ceil(h/4))^(1.720+ε)) time, where the
small fixed slack is for exact rational rectangular multiplication.
No transitivity, automorphisms, endpoint assignments, enumeration
output, or probabilistic tests are required. A purely combinatorial
fallback replaces 1.720+ε by 1.8. The input may be disconnected.

In the more general regime h=Θ(log n) and g/log log n→∞, the same
algorithm has time (n(Δ−1)^ceil(h/4))^(1.720+ε) n^o(1), even when
h/g is unbounded. No claim of an improvement near h=3g.

## 1. Unknown endpoints and all six checks

Fix four positive lengths with sum h, differing by at most one.
Enumerate all oriented simple paths of each length, from every
vertex; call the four path roles A_0,…,A_3. A compatible four-tuple
with respect to endpoints has the paths concatenating cyclically.
For every adjacent pair (including 3,0), its shared key carries
the actual vertex ID of the designated seam. Do not guess these
four vertex IDs or assume they are different. For an opposite
pair there is no designated endpoint, only a common singleton
tag used for that port's endpoint field.

For each pair form its common vertex-edge graph, a forest
subgraph of a path. For an adjacent pair remove the designated
seam vertex and all its incident edges; for an opposite pair
remove nothing. Let x be the number of remaining common vertices
minus the number of remaining common edges. It is a nonnegative
integer equal to the number of components, and is zero exactly
when the pair has no unwanted vertex identification. All six
x must vanish. In particular all physical anchors are different:
if two adjacent anchors coincide a single simple path would
have equal endpoints; an equality of opposite anchors would
appear in a forbidden pair overlap. The test also checks
anchor/private collisions and all private/private collisions.
Pairwise compatibility suffices for no repeated vertices in
the concatenation, and conversely every simple cycle satisfies
all tests. Each unoriented simple h-cycle gives exactly 2h
successful tuples, since every cyclic start and orientation
fixes its decomposition into the prescribed lengths.

## 2. Rank cap and multilinear keys

Let U be the union of two enumerated paths and I their common
vertex-edge graph before removing any designated seam. If they
have a common vertex, U is connected and r=|E(U)|−|V(U)|+1
satisfies comp(I)=r+1 by inclusion-exclusion:
each constituent path has one fewer edge than vertices. Removing
a single vertex of degree at most two increases the component
count by at most one. Disjoint paths have zero overlap. Thus a
cap is r_*+2, where r_* bounds the cycle rank of such a U.
Its number of edges is at most h.

For completeness, every graph with at most h edges, girth at
least g, and positive cycle rank r satisfies

  r ≤ floor(h/g) (2 ceil(log₂(2r))+1).

Repeatedly peel degree-one vertices, which preserves rank, and
suppress maximal degree-two chains in the remaining core,
remembering original edges. A component consisting of a single
cycle can be removed for rank drop one. Otherwise the compressed
multigraph has minimum degree at least three, and at most twice
its total current rank vertices by summing degrees. A loop or a
parallel pair is a compressed cycle of length one or two. In a
simple compressed graph, a BFS from any vertex through radius
ceil(log₂(2r)) must find a collision; otherwise even a binary
tree rooted there has more than 2r distinct vertices. This gives
a compressed cycle of length at most 2 ceil(log₂(2r))+1. Lift
its internally disjoint chains to a simple original cycle.
Deleting all its edges drops original rank by no more than the
number of compressed cycle edges: suppressing surviving chains
and peeling dangling remnants does not affect rank, and in the
compressed graph each edge deletion drops rank by at most one.
Repeat. Every deleted original cycle has at least g edges and
those deleted cycles are edge-disjoint, so there are at most
floor(h/g) iterations, proving the bound. It implies
r=O((h/g) log(h/g+1)): substitute r=(h/g)u and use the fact
that u exceeds a fixed multiple of log u for all large u.
Take r_* as the greatest r≤h satisfying the exact displayed
inequality (or zero), and cap R=r_*+2 by the actual maximum
possible number of vertices in a path. Then 0≤x≤R.

Encode x as the sum of matched positive vertex features and
negative unordered edge features, omitting the seam vertex and
incident edges only where applicable. Namespaces separate the
two kinds. Let P_R(x)=product(j−x, j=1..R). On x∈[0,R] the
polynomial is zero except P_R(0)=R!. As feature matches are
Boolean, expand the polynomial multilinearly, using distinct
subsets of at most R features. For a prescribed subset with u
positive and w negative features, its integer coefficient is

  c(u,w) = Σ_i Σ_j (−1)^(u+w−i−j)
                   binom(u,i) binom(w,j) P_R(i−j),

where 0≤i≤u and 0≤j≤w. This is ordinary Boolean Möbius inversion
on just the prescribed subset, so the coefficient does not depend
on names or other features of the path.

Each path emits a signed row indexed by its THREE pair ports.
For each port choose an arbitrary subset of eligible features
of size ≤R, including the empty subset. A key is the endpoint
(or singleton tag) together with the chosen canonical subset.
Assign each pair coefficient to one fixed incident role and
1 to the other, multiplying the three contributions locally.
Coalesce rows by exact integer sum. The equality join on the six
port variables sums, for each endpoint-compatible path tuple,
the product of its six killer values. This identity is by
distributivity even when the same physical vertex occurs in
several ports; each port has its own independent feature choice.
Therefore divide its scalar result by 2h(R!)^6.

Let D=Δ−1, let F=2h+1 bound the number of features per path,
and put S=Σ_{j=0}^R binom(F,j) (terms with j>F omitted).
The number of emitted rows across all four roles, before
aggregation, is at most

  M=O(n D^ceil(h/4) S^3).

With h/g fixed, S is polynomial in h. More generally, when
g≫log log n and h=Θ(log n), R/h=O(log(h/g+1)/g)=o(1); the
binomial entropy bound gives log S=o(h). This explains exactly
why allowing distinct subsets rather than ordered repeated
tuples matters for the growing-ratio extension.

## 3. Exact sparse typed Pasch contraction in M^(1.720+ε)

Four aggregated tables, each of size at most M, are indexed by
the three incident ports of K4. The six port domains are typed.
There is one signed weight per row; omit zero rows. For a
specific port value define its two fiber sizes in the original
aggregated tables. Discard values absent at either endpoint.
At cutoff D0=ceil(M^.5795), call the remaining value heavy when
both fibers exceed D0, light otherwise. The 64 heavy/light masks
of the six typed ports partition the join. Restrict each table by
its incident masks using the original fiber sizes. This gives an
exhaustive and disjoint partition even with cancellations. In
each heavy-only port domain there are O(M^.4205) values.

**All-heavy mask.** Pair roles 0,1 and 2,3 across their shared
variables. In the first pair combine the two other port indices
of each role into an outer index; each outer domain has size
O(M^.841), the inner shared port has size O(M^.4205). Express
the weighted pair join aggregated by its four remaining cross
ports as an exact rectangular product. The second pair has the
same bound. Each product costs O(M^(.841*2.042776+ε)) using the
primary bound for exponent ω(1,.5,1); isolating all input/output
entries is cheaper. Take the dot product on identically ordered
cross keys, in O(M^1.682) time. The FMM exponent without slack
is 1.717974616, below 1.720.

**Any light mask.** Choose its first light port ij. Enumerate
compatible row pairs along ij; at least one fiber is at most
D0 for each value, so summing the count over which side is
small gives at most 2MD0 pairs. Let k,l be the opposite roles.
Project each pair to a weighted request indexed by
u=(ik,jk) and v=(il,jl), and coalesce equal requests. There are
O(M^1.5795) requests. In the remaining two tables, let A_u
and B_v be the fibers over their common middle port kl. Their
total row membership is O(M). The residual scalar is the
sum over requests of request weight times dot(A_u,B_v).

If one queried fiber size is at most ceil(M^.1405), scan that
fiber with exact lookup in the opposite table. The total is
O(M^1.720) up to log factors, regardless of which side was small.
Discard these handled requests. Each retained side has
O(M^.8595) distinct queried keys. Restrict to keys occurring in
retained requests. If a middle value occurs on at most
ceil(M^.720) retained keys on either side, enumerate its two
membership-list pairs and look up the retained request weights.
The total is again O(M^1.720), summing small-side cutoffs times
opposite memberships. Discard these handled middle values at
both sides. Every remaining middle value occurs on more than
M^.720 keys on both sides, and there are O(M^.280) such values.
Build dense matrices on retained u, middle, retained v and
multiply exactly; then use only the retained requests in the dot
product. This is bounded by dimensions
N0 × N0^.33 × N0 for N0=O(M^.8595), because .280 < .33*.8595.
By primary ω(1,.33,1)≤2.000092, the multiplication exponent is
1.719079074 without slack, below 1.720. There are disjoint
branches for scanned requests and for middle values within the
remaining requests, so each term is evaluated exactly once.

The rectangular bounds are from Alman, Duan, Vassilevska
Williams, Xu, Xu and Zhou, https://arxiv.org/html/2404.16349,
Table 1 (the .33/.5 entries, not stronger later conjectures).
They use tensor algorithms over fields including Q; a fixed
exact rational bilinear base with sufficient exponent slack
can be recursively applied. Fixed denominators and bounded
coefficient growth per recursion level add O(log M) to exact
integer numerator/denominator bitwidth. The emitted coefficients
have O(R log(h+1)) bits from the explicit Möbius formula, and
aggregation and all constant-degree scalar contractions add
O(log M) bits. Keys use O(R log n) bits (edge IDs can be endpoint
pairs). Thus deterministic exact arithmetic, sorting, and
lookups cost poly(h,log n) factors, only polylog in the headline
regime. Ceilings change only constants.

**Elementary fallback.** Choose heavy cutoff M^.6, scan fibers
≤M^.2, sweep middle values of membership degree ≤M^.8. In the
all-heavy case pair enumeration costs at most M(M^.4)^2=M^1.8.
Light-pair requests number ≤M^1.6. Small scans and low-middle
sweeps each cost M^1.8, and the remaining ≤M^.8 keys per side
and ≤M^.2 middle values allow direct dense dot in M^1.8. No
matrix algebra is needed for this fallback; replay uses it.

## 4. Model-matched comparisons

For D=Δ−1 and h=c log_D n+O(1), the exponents of the explicit
previous signed two-half method, published companion's
three-path reduction plus AYZ weighted triangle, and the new
four-path reduction plus the bound above are respectively

  1+c/2 ; (2w/(1+w))(1+c/3) ; (1.720+ε)(1+c/4).

Here w=2.372 is the conservative square exponent used by the
companion and justified by the same primary paper. A fixed small
ε (e.g. .001) gives strict gain over both for every c≥11.
On the nontransitive degree-six high-girth family (LPS with a
sparse set of non-tree edges removed) from the companion, one
can choose h as the least dyadic integer ≥11 log_5 n. Bounded
h/g holds, and the previous explicit two-half enumerator has
Ω(n D^floor(h/2)) records there, by the earlier nonbacktracking
walk/rare repeater proof. This is not claimed as a lower bound
on the three-path runtime or on other exact algorithms; it
compares derived upper exponents for the three/four contractions
and actual enumeration cost for the explicit half baseline.

The closest generic exact primary bound remains
Björklund–Husfeldt–Kaski–Koivisto, ISAAC 2018 Cor. 3
(https://doi.org/10.4230/LIPIcs.ISAAC.2018.17), whose looser
bounded-degree dependence does not require girth. AYZ exact
sparse triangle is a prior primitive, not invented here.
Giscard–Kriege–Wilson enumerate connected vertex sets, and
the newer fixed-pattern bounded-degeneracy or approximate
cycle algorithms do not supply the same growing-length
adjacency-only bound. No worldwide priority or generally best
algorithm claim. This is an asymptotic comparison, not a
wall-clock benchmark on the enormous analytic family.

## 5. Exact replay scope

Run python3 replay.py using the standard library. The test-only
sweep determines exact small caps by a literal pair audit, then
performs the six-port reduction and the separate elementary
exact backend and compares totals with independent simple-path
DFS. A split figure-eight demonstrates why opposite-pair checks
are essential: all four adjacent tests pass, one opposite pair
has an extra common interior vertex. Independent signed weighted
Pasch fixtures exercise heavy and light masks. The replay does
not benchmark or execute fast rectangular matrices.
This is a written proof with external exact controls, not a
Lean formalization.

Run python3 rect_replay.py for an independent additional check of
the two matrix layouts. It uses an exact scalar dense engine in
place of fast multiplication, exercising all-heavy pair matrices,
small queried fibers, the small middle sweep and dense middle
dot products, with signed outputs checked against literal joins.
