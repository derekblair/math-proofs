# Two restricted dead ends for exact minimum-witness Boolean product

The exact problem is: given Boolean matrices A,B of order n, for every i,j
return the least k with A[i,k]B[k,j]=1, or a sentinel if none. The best
same-model upper bound located is [Rectangular matrix multiplication from
polynomial products, §Applications](https://arxiv.org/html/2610.10494),
which reports the exponent 2.5 (with its stated o(1) exponent convention)
by standard blocking, as reviewed by [Cohen–Yuster](https://math.haifa.ac.il/raphy/papers/min-witness.pdf), who trace that initial blocking method to Kowaluk–Lingas.
The same recent rectangular paper separately gives 2.4999 for unweighted
directed APSP using [Alman–Vassilevska Williams](https://arxiv.org/html/2610.06783).
One LCA per pair in a DAG is a different problem with a faster specialized
algorithm; a witness minimizing a specified global middle order is not an
arbitrary LCA. This packet does not give a faster min-witness algorithm.

## A tight barrier for fixed additive encodings

For one output's b-bit witness vector, let W⊆[b] be its support.
Suppose a finite-capacity exact decoder sees only a fixed additive
sketch S(W)=Σ_{k∈W}s_k in an abelian group (a direct product permits many
channels), and must return min W including the empty sentinel. Then
all 2^b distinct supports have distinct sketches. If W and U collide,
subtract the terms of their intersection from both sides. The disjoint
remainders still collide and have different minima, allowing the empty
sentinel. Thus at least b bits are necessary. Binary encoding into
Z/2^bZ attains b bits, with minimum given by the least set bit.

The same model with public coins independent of W and per-input error
at most ε<1/2 needs at least (1−H₂(ε))b bits of worst-case fixed capacity.
Let X be the uniform bit vector, R the seed, and M its encoded sketch.
Given i, R and prefix X[1..i−1], subtract the known prefix contribution
from M. Decode the minimum of the residual support and output whether
it equals i. This estimates X_i at error at most ε because the residual
is a legitimate fixed support regardless of R, and the decoder may use
fresh coins (or all coins may be included in R). Thus
H(X_i|M,R,X_<i)≤H₂(ε), by binary Fano. Chain rule yields
I(X;M|R)≥b(1−H₂(ε)); capacity bounds it above. This is an application of
standard one-way Augmented Index, not a new communication complexity
technique; see [Chakrabarti–Cormode–Kondapally–McGregor](https://arxiv.org/abs/1004.3304).

In particular, per-cell products over word-size groups with coefficients
fixed independently of A,B cannot alone identify earliest witnesses
from o(b/log n) combined output words. This is not a batched matrix
multiplication time lower bound: a decoder that reads its input rows,
uses adaptive split queries, shares information across cells, uses a
nonadditive operator, or manipulates arbitrarily large exact scalar values
at unit cost is outside this theorem. Neither do we multiply this
per-output information bound by n².

## A tight materialized-output barrier for isolated-label unweighted APSP gadgets

Consider an explicit black-box reduction using any number of unweighted
directed APSP instances. In instance g, each of n row-source and n
column-sink terminals is present. A fixed shared transit gadget (independent
of the Boolean matrices) has entry/exit ports for every enabled witness
label k. The row supplies exactly its A-entries as unit arcs to entry
ports, and exit ports supply exactly the B-entries as unit arcs into a
sink; sources have no entering arc and sinks have no leaving arc. The
gadget is isolated-label: an enabled entry reaches an enabled exit iff
their labels agree. One may disable any labels per gadget. This condition
is forced for constructions that require each graph individually to have
a source-to-sink path only when there is a genuine witness: take both
input supports to be singletons, at different labels.

Let d_g(k) be the entry-to-exit shortest hop count, infinity for a
disabled label. On a witness set W the source-to-sink distance is
2+min_{k∈W} d_g(k), with unreachable represented by infinity. The
common decoder must return the true min from the tuple of these
distances for that cell; it has no additional access to A,B or to
auxiliary distances. Any set W is realizable at a fixed target cell.
Compare W={k,k+1,…,n} with W'={k+1,…,n}; their answers differ.
Some gadget g must therefore have d_g(k)<min_{l>k}d_g(l). Call that
label a strict suffix record for g. If r_g is the number of finite
strict suffix records, then Σ_g r_g≥n. Distances for these records
are distinct nonnegative integers, without assuming monotonicity
for other labels.

In a fixed gadget, choose a shortest directed path for every record.
The paths for different record labels are vertex-disjoint: a shared
vertex would splice the prefix of one and suffix of the other into
a cross-label path, contradicting isolation. A record of length d uses
d+1 vertices, and the r_g distinct lengths give at least
r_g(r_g+1)/2 transit vertices. Including the terminals, the APSP
instance size s_g is Ω(n+r_g²). In particular one graph needs Ω(n²)
vertices; g>0 graphs together need Ω(n²/g+n) transit vertices by
Cauchy–Schwarz, plus terminals. For every g,

    s_g² = Ω(max(n²,r_g^4)) = Ω(n^{3/2} r_g),

using r_g≤sqrt(n) or r_g≥sqrt(n). Summing gives Ω(n^{2.5}) entries
merely to materialize the full APSP answers, even with an output-linear
oracle, for any number of graphs in the reduction. The order of this
output-volume bound is tight: partition witnesses into Θ(sqrt(n))
intervals, give each gadget disjoint paths with lengths 0,...,b−1
for its own interval of b≍sqrt(n) labels, and use the earliest interval
with finite distance plus its offset. Each graph has Θ(n) vertices and
the full output is Θ(n^{2.5}); the statement does not assert an actual
APSP implementation at this total time.

This is not a lower bound for min-witness, unweighted APSP, partial
distance APIs, circuits with overlapping and intentionally spurious
transit paths, or reductions that exploit joint auxiliary information.
It diagnoses why directly swapping a faster black-box full APSP routine
into the isolated-label gadget design cannot close the actual gap.

## Why sparse selected masks are not sparse actual matrix products

For blocking, the first-positive block can have any desired selected
pair mask on (n−b) rows and all n columns, even when the selected
block's true Boolean product is the full all-ones matrix. Use the
first n−b inner labels one per row: A in that range consists of
singleton row supports, and B stores the complement of the requested
mask. In the final block use one label with A and B both all ones.
A pair on those rows reaches the final block as its first witness
block exactly when it is in the arbitrary chosen mask. The other b
rows do not affect this restriction. Thus a subroutine promised
sparse actual output, e.g. [Abboud et al., sparse matrix
multiplication](https://arxiv.org/abs/2309.06317), cannot be invoked
on this promise merely because the desired mask is sparse. This does
not exclude computing wanted entries directly. The thin arbitrary
wanted-entry primitive of [Alman–Vassilevska Williams §4.1](https://arxiv.org/html/2610.06783)
accepts D≤n^{0.1204...}, far below the coarse block size; straightforward
independent preprocessing of all n/D fine blocks using their
explicit Corollary 26 costs a bound n³/D^{1.063}, at best
n^{3−1.063/18} ≈ n^{2.941}, before querying anything. This is the cost
of that direct composition, not a lower bound on sharing preprocessors
or on adaptive masked refinement.

Run `python3 verify.py` for exact small signed-encoding collision and
isolated-path shortest-path controls, plus randomized Boolean masks
checked against literal earliest-witness enumeration. These are
controls on the proofs, not a runtime benchmark or Lean formalization.
