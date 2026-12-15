# Exact simple-cycle counts just below triple girth

**Theorem.** Fix maximum degree Δ≥3 and let D=Δ−1. An unweighted
simple undirected n-vertex graph is given by adjacency lists, with a
known lower bound g on its girth. For h=2g+C, 0≤C<g, and h=O(log n),
the exact number of unoriented simple h-cycles is computable
deterministically in

  soft-O(n² + n D^(w g/(w+1)+C/2)).

On connected vertex-transitive inputs, promised but not verified,
the bound improves to soft-O(n+D^(w g/(w+1)+C/2)). On that class the
actual girth can be computed from one BFS, so no girth advice is
required. Here w is a fixed available exact rational square matrix
multiplication exponent below 3, including fixed slack where needed.
For arbitrary h replace the soft overhead by poly(h,log n). No
claim at h=3g. This is a written theorem with exact external controls.

## 1. Repeated-root correction recalled

At a vertex o, let T_o count indexed oriented closed length-h
cyclically nonbacktracking walks through o. A directed-edge transfer
for each first dart, rejecting its reverse as closing dart, computes
this in O(nh) additions. Any repeat gap in such a walk is at least
g: a nonempty linearly nonbacktracking closed walk contains a simple
cycle (take a shortest closed subsegment; loops or immediate reversal
are impossible). Thus every repeated vertex appears exactly twice
when h<3g.

For each nonsimple rooted word W, write q for the number of distinct
repeated vertices. Mark one of the 2q indexed repeated positions and
give it weight 1/q. Rotation to the mark, retaining the original
start as an offset, bijects these marked objects with repeat-started
words and h possible offsets, even for periodic words. So the total
number of nonsimple rooted words is h/2 times the sum of 1/q over
repeat-started words. If M_o is the weighted sum at repeat start o,
the simple-cycle count is

    (sum_o T_o − (h/2) sum_o M_o) / (2h).

Transitivity makes each summand constant. A single-root BFS gives
actual girth as min(d(u)+d(v)+1) over non-tree edges: it is an upper
bound for a cycle length, and a shortest cycle through o supplies
a non-tree edge whose two depths sum to at most g−1.

Split a repeat-started word at its next visit to o. The two closed
linearly nonbacktracking arcs have lengths a,b≥g summing to h.
Count only a≤b, multiplying by two if a<b (swap the ordered arcs);
when a=b keep all ordered pairs. Test both cyclic seams by the
first and last neighbors of o.

An arc of length a consists uniquely of a simple stem of length s
followed by an oriented simple core cycle of length a−2s and the
reversed stem. Peel opposite first/last darts until the remaining
closed walk is cyclically nonbacktracking. Its length is positive
(linear nonbacktracking rules out peeling an interior reversal),
at least g, and at most g+C<2g, so it is simple. The peeled stem
cannot repeat internally because its length is <g. Its final edge
is not a core edge by linear nonbacktracking. If an earlier stem
vertex lay on the core, its remaining stem segment and a shorter
cycle arc would have total length ≤ s+(a−2s)/2=a/2<g and be distinct
paths with the same endpoints, impossible. Thus they are disjoint
apart from the attachment. Conversely these local properties
suffice. A nonroot stem vertex, including a positive stem's
attachment, appears twice in its own arc with the terminal o
omitted. In a seam-valid pair it cannot also appear in the other arc,
since three appearances are impossible. Thus for stems s,t,

    q = |V(short core) ∩ V(long core)| + s+t + [s+t>0].

The indicator accounts for o when one or both stems are positive.
Both stems zero means o is in both cores and already counted.

## 2. Do not enumerate the longer core

Fix lengths a≤b, stem sizes s,t, and the four first/last root
neighbors that pass the cyclic seam tests; these choices cost only
poly(h) at fixed degree. The three sparse relations correspond to:

* A: an oriented short core at the end of its stem from o,
  enumerated with that stem; its root-neighbor slots are known.
* B and C: the two balanced halves of the longer core, both
  oriented from its attachment w to its other join endpoint d.
  Each independently records the same candidate stem of length t
  from o to w. Require each half to avoid the stem apart from w.
  If t>0 the two root neighbors are both the first stem neighbor;
  if t=0, the two root neighbors are the initial neighbors of B
  and C respectively. Traversing B forward and C backward gives
  the required oriented long arc after adding the stem.

The B/C key includes the complete oriented long stem and d. This
guarantees both endpoints and the long stem agree, without guessing
any of them outside the enumeration. Simple halves have w≠d.
Their unwanted intersection, after removing both endpoint labels,
is a forest of paths. If its component count is x, the signed
killer P_R(x)=product(j−x,j=1..R) with cap R equals R! on an
admissible pair, zero otherwise. Use positive common vertex
features and negative common undirected edge features, within
the two paths after endpoint removal. Expand the polynomial
into powers of the matched-feature sum and emit ordered tuples
repeated as needed (the number of features is O(h); degree R
below is fixed). Assign coefficient and signs to one side.

An oriented short core of length m=g+c at one attachment can
be listed in O~(D^(g/2+c)) using its balanced simple halves and
matching their terminal vertex and disjoint interiors. Each half
has O(D^(ceil(m/2))) rooted records globally, but at most
O(D^(ceil(c/2)+O(1))) per terminal: trim enough of its suffix to
ensure its prefix is shorter than g/2, unique for each suffix
first vertex: two possible prefixes of length k<g/2 at the same
endpoints would form a cycle of length ≤2k<g. Enumerate the
possible suffixes backward.
There are O(D^s) short stems, so A has at most O~(D^(a−g/2))
records including setup. For each of B,C, stem enumeration
costs O(D^t) and half listing O(D^ceil((b−2t)/2)), giving
O~(D^(b/2)) records in each relation including setup. Local search
can use bounded-size stacks and touched vertex IDs rather than
clear an n-array per stem.

## 3. Recover the overlap histogram by a weighted triangle join

For any simple cycle and simple path, the common vertex-edge graph
is a forest of paths, including isolated vertices, because it is a
subgraph of the path. The same holds for the B/C pair. Each path
or core here has length <2g. Cover it by at most seven overlapping
path segments of length ≤floor((g−1)/2). Any pair of these
short segments together have fewer than g edges, so their union
cannot contain a cycle. Their intersection is therefore
empty or connected by uniqueness of forest paths. The resulting
≤49 segment intersections cover all common vertices. Removing
two designated endpoint labels can break one segment
intersection into at most three parts. Thus R=147 suffices for
all three port types, even on deliberately invalid tuples.
For A/B and A/C do not remove any endpoint, and no equal-core
exception occurs since one side is a simple path.

For an evaluation point z>0, compute z^{|V(A)∩V(B)|} and
z^{|V(A)∩V(C)|} via the following exact forest overlap moments.
Emit all contiguous undirected subpaths (including vertices,
canonical up to reversal) within the path or core; within
an oriented cycle use clockwise starting points and prescribe the
number of vertices between one and the cycle length. A common
component with ℓ vertices has ℓ−i+1 matches of size i for i≤ℓ.
For F_j(i)=(z^i−1)^j for i≥0 and F_j(−1)=0, apply weight
F_j(i)−2F_j(i−1)+F_j(i−2) to each matched subpath of size i.
Telescoping on each component gives a power sum
p_j=Σ_components (z^ℓ−1)^j. By Newton identities, Σ_{j=0}^R e_j
of these component variables is exactly ∏_components z^ℓ.
A finite explicit polynomial for e_j is 1/j! times the sum over
σ∈S_j of (−1)^(j−#cycles(σ)) times the product of p_|C'| over the
permutation's cycles C'. Thus each port emits monomial-tagged
tuples of subpath features, matching their exact canonical names;
give the coefficient and subpath weights to one side.

For a B/C pair surviving its killer, the two vertex sets meet
precisely at w,d. To avoid counting these shared vertices twice in
the exponent, on A/B add one extra key slot: A chooses an arbitrary
subset of at most two of its core vertices, B chooses an arbitrary
subset S of {w,d} and gets multiplicative weight (z⁻¹−1)^|S|.
Matching subsets and summing multiplies the per-pair polynomial
by z^{-|{w,d}∩V(A)|}; this is the expansion of a product of two
factors 1+(z⁻¹−1) 1_{v∈A}. No guessing host vertices outside the
three path records occurs. For invalid B/C pairs the zero killer
makes the exact value irrelevant.

Every row has two incident ports. This creates three signed
weighted binary tables, whose scalar triangle contraction,
divided by R!, is exactly the sum of
z^{|V(short core)∩V(long core)|} over admissible triples
for this cell. It follows by distributivity even if a feature
appears in multiple ports. Each table emits only poly(h) rows
per arc/half for fixed cap, since a feature key contains constantly
many O(h)-length subpaths. Duplicate rows are summed exactly.
Evaluate at z=1,...,h+1 and interpolate. Nonzero evaluation points
avoid division by zero. The coefficient histogram gives q using
the prescribed stems, then adds 1/q to M_o.

All field and integer arithmetic is exact. Clear denominators
for the per-row Newton coefficients with a fixed R!, and
the endpoint compensation with z²; rectangle or square
matrix operations may use a fixed exact rational bilinear
base. Growth over logarithmic recursion depth adds only O(log n+h)
bits beyond input weights. Subpath weights use O(R h log(h+1))
bits, interpolation and 1/q denominators have polynomial bit
length in h (common factorials suffice), and all key sorts cost
poly(h,log n) overhead.

## 4. Unbalanced sparse triangle bound

In logarithms to base D, the three support caps up to polynomial
factors are p=a−g/2 for A, and q=b/2 for both B,C.
(Here q is a support exponent, not the repeat count in §1.)
For time target exponent z0, test in each incidence port whether
its local fiber is at most D^(z0−opposite incident table exponent).
At a light port, enumerate a wedge across the two incident
tables, with the smaller-threshold side multiplied by at most
the total record count of the opposite side. Probe the third
signed row and count the triangle only at its first light
seam, excluding double counts. This costs O~(D^z0).
In a seam where both endpoint incidences are heavy, the number
of possible key values is bounded by the incident support product
divided by D^z0. The remaining three domains have exponents
x=p+q−z0 twice (A/B and A/C), and y=2q−z0 (B/C).
Restrict every role to those keys.

If p≤q, then y≥x: multiply the (x,y,x) matrices by blocking
the long inner axis into square chunks, incurring exponent
w x+(y−x). Balancing with z0 gives

    z0 = (q−p+w(p+q))/(w+1).

If p≥q, then x≥y: block each outer axis into squares of side
D^y, incurring exponent w y+2(x−y). Balance at

    z0 = (2(p−q)+2wq)/(w+1).

Here z0≥max(p,q), both dimensions are nonnegative because
p,q>0 and p<2q in the latter case (a≤h/2 and C<g), and padding
to integer blocks changes only constants. Reading the output
and taking the signed dot costs no more than the multiplication.
Include polynomial overhead via a common poly(h) rescaling of
the support caps.

The two formulas are affine in a on either side of p=q.
At a=g and a=h/2 they both equal w g/(w+1)+C/2, and at the
breakpoint p=q they equal (2w/(w+1))(g/2+C/3), no larger
because 2w/(w+1)<3/2. This proves the global target stated at
the start over all lengths, even when one extreme is not
attained for integer parity. For a nontransitive graph sum
over all roots; the total trace term is O(n²h). For the
vertex-transitive promise use only one root as in §1.

## 5. Quantitative scope and primary comparators

With the conservative SODA-2025 square exponent w=2.372
(https://arxiv.org/abs/2404.16349, with slack), w/(w+1)=593/843.
The previous near-double-girth correction in PR #156 has
leading exponent g/2+C, so our correction exponent is better
when C>(343/843)g (about .407g). At h=3g−O(1) the new
leading exponent is (2029/1686)g+O(1)≈1.20344g,
versus the previous bound 1.5g+O(1).

The earlier explicit balanced-half enumerator on arbitrary
hosts has O~(n D^(g+C/2)); the new bound is strictly smaller
for g=Ω(log n) and g+C/2>(1+fixed margin)log_D n.
For an explicit common input family take fixed degree-six
bipartite LPS graphs and optionally delete ceil(n/log² n)
non-tree edges, preserving connectedness and retaining the
girth lower bound g≥(4/3)log_5 n−O(1). Choose even h=3g−O(1)
strictly below 3g. The old half enumeration actually has
Ω(n D^(h/2)) paths (or Ω(D^(h/2)) from any fixed root on
the undeleted transitive graphs): the rare-repeat conditioning
argument in the three-path companion to #156 gives a simple
path with probability 1−o(1) in O(log n) NB steps. This is
an asymptotic separation for that explicit method, and a
comparison of proven bounds for the previous correction, not
a global lower bound for exact counting. Nothing is claimed
at lengths h≥3g.

Björklund–Husfeldt–Kaski–Koivisto ISAAC 2018 Cor. 3
(https://doi.org/10.4230/LIPIcs.ISAAC.2018.17) gives the
broader but larger O(n(2D)^ceil(h/2)h²log n) bound without
a girth promise. Giscard–Kriege–Wilson
(https://arxiv.org/abs/1612.05531, Theorem 1 and §3) explicitly
enumerate connected induced vertex sets up to size h. On the
same LPS-deleted family there are Ω(nD^(h−1)) connected induced
h-sets: with probability 1−o(1) a uniform nonbacktracking walk
of length h−1 is an induced path. To see this, apart from
the rare-repeat events already discussed, any chord in a
simple path must join positions ≥g−1 apart. Condition up to
k=floor((g−1)/2) steps before the later index. At most Δ
endpoint targets (neighbors of the earlier vertex) and at
most one k-step simple route to each give probability
O(ΔD^(−k)); the union bound over O(h²) positions is o(1).
The probability of taking a deleted edge is o(1) because
each dart position was uniform on the original regular graph.
An induced path vertex set accounts for exactly two orientations.
This is actual enumeration work for their algorithm, not just
its published upper bound. The directed-edge trace below 2g
in Dehghan–Banihashemi https://arxiv.org/abs/1903.08332 is
prior; their spectrum-only obstruction at ≥2g is compatible
with the current full-adjacency method. No literature priority
or globally best assertion.

## 6. Replay

Run python3 replay.py with standard-library Python. The test
uses literal small graph path lists, computes actual small
overlap caps for semantic compression, uses a sparse scalar
engine in place of fast multiplication, independently compares
every interpolated histogram with literal splits, and verifies
global counts with a separate simple-path DFS. This is not
an optimized complexity implementation, large-input benchmark,
or Lean formalization.
