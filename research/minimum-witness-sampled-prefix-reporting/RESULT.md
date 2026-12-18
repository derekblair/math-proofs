# Exact sampled-prefix triangle reporting for sparse minimum witness

This packet tests a different route to exact minimum witness, comparing
on the same all-cell sparse-input model: n×n Boolean inputs with total
nonzeros m=O(n^x), x=3/2 or 5/3. The incumbents in
[working draft #252](https://github.com/derekblair/math-proofs/pull/252)
are n^{9/4+ε} at x=3/2 and n^{113/48+ε} at x=5/3.
The [dense literature benchmark](https://arxiv.org/html/2610.10494)
is n^{2.5+o(1)}, and is not used as the comparison. This pass does not
improve either sparse exponent.

## Sampling and the exact residual requirement

Sample middle labels independently at probability p. For a pair (i,j)
set c_ij to the minimum *actual* sampled witness, or to n+1 if none.
For every pair report precisely the triangles (i,k,j) with k<c_ij.
The original minimum is the smaller of c_ij and the least reported k;
a sentinel output means no witness. Thus correctness is deterministic
given the sample and an exact reporter. The small residual controls
runtime, not correctness.

If (i,j) has q true witnesses in order and X_ij is the number before
the first sampled witness, P(X_ij≥t)=(1−p)^t for integer 1≤t≤q,
and vanishes for t>q. Let T=ΣX_ij. Then E T≤n²(1−p)/p, and
P(max X_ij≥t)≤n² exp(−pt). This argument uses no independence
across different cells. To make sampled shape deterministic, condition
by rejection on at most 4pn+O(1) sampled labels and at most
4pm+O(1) nonzeros incident to them, where m is an input upper bound.
Each violates its bound with probability at most 1/4 by Markov, even
though large degree labels can correlate many edges. Acceptance
probability is at least 1/2, so both the moment and the tail grow by at
most a factor two. On accepted samples deterministic #252 can compute
the sampled minima (pad other labels with zeros, preserving order).
At p=n^{−1/4} and x=3/2 this costs n^{17/8+ε}; at p=n^{−1/3}
and x=5/3 it costs n^{13/6+ε}. Expected sample generation and
incident counting is only O(n+m). These are preparation costs,
not the final algorithm time.

## Exact pair-specific reporting with two-sided ragged intervals

The following is a constructive output-sensitive reporter, using
ordinary exact rectangular multiplication and arbitrary requested
cutoffs, not assuming they arose from samples.

Use d to classify middle labels as light if either factor degree≤d;
enumerate their complete rectangles and report just triples strictly
under the cutoff. This costs O(dm). Keep the surviving h≤min(n,m/d)
labels in original order. Partition them into consecutive blocks of
length b≈n^γ and compute full exact Boolean products for initial
blocks. For each pair, mark only positive blocks that begin strictly
below its cutoff. Such a mark is complete if the whole block lies
below cutoff; otherwise it is partial. Test all initial block products
and dispatch marks in O(n^{w(γ)+ε}(1+h/b)) total, including assembly
and product readback. Zero products need no marks.

At an active block, if a row of A or a column of B has at most u
nonzeros in the block, scan that sparse list and report exactly the
intersection witnesses below cutoff. Otherwise retain the rows and
columns of continuing marks and compute their two daughter
subproducts. A parent mark sends a mark to every positive daughter
whose label interval begins below cutoff. At a singleton this
reports the label iff eligible. This is a partition across disjoint
middle intervals: every eligible heavy triple follows exactly one
positive path and is reported once. Every complete mark has at
least one actual residual witness, and at most one partial mark
per cell is present at a fixed depth, since intervals are disjoint
and ordered. Thus the total mark count at depth is at most T+n².
Partial products may give positives entirely after cutoff; they cannot
increase the count beyond one partial mark per cell per depth.

For each block, construct row/column counts and interval-local
adjacency lists by splitting sorted sparse lists, in O(m+n²) per
depth before marking costs. Since retained rows and columns each had
more than u nonzeros in their parent, the sum of the larger daughter
outer dimensions is O(m/u) at every depth. The same rectangular
charge as in #252 is O(r n^{w(γ)−1+ε}) per daughter, for
r=max(number of retained rows, number of retained columns)
and any daughter inner length≤b. It follows by padding both outer
sizes to r, using the
[all-field curve](https://arxiv.org/html/2610.30054v1), and bounding
the exponent by log_n r+w(γ)−1. All sparse leaf scans and mark
overhead cost O(u(n²+T) log n) with u≥1. Output writing is charged
there too. Therefore, suppressing polylogs and n^ε,

    reporter = n² + dm + n^{w(γ)}(1+h/b)
               + n^{w(γ)−1}m/u + u(n²+T).

For any fixed s>0 and p=n^{−s}, the explicit expected worst-case charge
u n^{2+s} makes it fail to match #252. At x=3/2, matching 9/4 needs
log_n u≥1/4 by refinement because w≥2; the listing scan instead
requires log_n u≤1/4−s. For x=5/3 and δ=17/48, matching 2+δ
requires log_n d≤1/3+δ and log_n u≤δ−s. Refinement requires
w≤4/3+2δ−s<49/24, so γ<2/3. On the worst-case surviving-length
envelope, initialization then exceeds 2+δ since
min(1,x−log_n d)≥4/3−δ and w(γ)−γ>11/8. This is only an
infeasibility of these explicit sufficient charges, not a lower
bound on actual running time. Replacing listing by left-only
minimum recovery avoids the T term, but recovers #252's original
single-branch principle, not a speedup by residual reporting.

For reference a simpler exact reporting implementation scans all
block products, then scans all b labels for each positive full
mark and for the at most n² fringe marks. With b≈n^{(1−s)/2},
its expected upper bound is n^{2.5+s/2+ε}; it does not exploit
input sparsity and is weaker here.

## Why unfiltered triangle output is not the residual

This failure is not repaired by first computing the nonzero Boolean
product and discarding empty cells. Partition each outer side into
two equal halves. Choose h≈n^{x−1}. In the early labels place h
identical rectangles on each of the two diagonal pairs of halves.
In a disjoint later contiguous block, repeat h rectangles on each
diagonal again; no cross rectangle occurs in this block. At the
very end put one witness rectangle for each off-diagonal pair of
halves. This gives m=Θ(n^x) and *all* output cells positive.

If each diagonal is hit by the sample in its early labels (with
probability at least 1−2(1−p)^h), then its cutoff is before the
late block. Every off-diagonal cutoff is after the late block,
whether or not its last witness was sampled. Thus the cutoff
mask on the late block is exactly the off-diagonal pairs and
projects onto **all** rows and columns. The masked output is
empty, but unrestricted reporting after projection lists
Θ(h n²)=Θ(n^{x+1}) late triangles. The same follows after
sample rejection conditioning since it multiplies failure
probability by at most two. For the sampled rates above the event
holds with high probability. This rules out dropping the
pair-specific masks in favor of row/column projection or
replacing the number of triangles in an ordinary listing call
by T. It does not rule out decomposing actual masks (this
particular mask has two rectangles); no lower bound is claimed.

## Independent comparison and remaining target

[Björklund–Pagh–Vassilevska Williams–Zwick, Listing Triangles](https://www.rasmuspagh.net/papers/fastri.pdf)
gives dense ordinary listing time
n^ω+n^{3(ω−1)/(5−ω)} t^{2(3−ω)/(5−ω)} up to logarithms.
Even granting a single filtered call at that bound (which the theorem
does not give), substituting ω=9/4 and t=n^{2+s} yields
27/11+6s/11, worse than either #252 target. The sparse theorem
counts query edges in m; the general dense cutoff matrix supplies
n² such edges, so factor sparsity alone cannot instantiate its
m at n^x. [Vassilevska Williams–Xu](https://people.csail.mit.edu/virgi/6.s078/papers/trilistexacttri.pdf)
studies reporting up to t arbitrary triangles per edge, not those
strictly before arbitrary per-edge thresholds. Its reduction
is not by itself a prefix reporter.

The latest stronger thin selected-entry primary result located,
[Majdoddin arXiv:2610.17420, Theorem A](https://arxiv.org/html/2610.17420),
extends [Alman–Vassilevska Williams Theorem 24/25](https://arxiv.org/html/2610.06783)
to inner length D≤n^{0.17227…}, computing counts and not listing
witnesses. At D≤n^{1/18} the explicit preprocessing term is
n²/D^{0.092} and query time D^{0.403}; applying a separate
preprocessor to every heavy chunk in h labels charges
n²h/D^{1.092} even before reporting or adding daughter trees.
At h≈n^{3/4} (the #252 optimized envelope at x=3/2), the best
stated D in that corollary gives exponent 2.75−1.092/18≈2.6893.
The D≤n^{1/14} corollary charges 2.75−1.077/14≈2.6731.
Even extending to the full 0.17227 length, the reported
preprocessing saving vanishes near that limit, and ordinary
independent application does not justify a 9/4 bound.
The required primitive is exact threshold-aware reporting (or
mask-aware discovery of the very first residual witness) with
shared preprocessing across disjoint middle intervals and both
sparse factors. No such bound is proved here.

Run `python3 verify.py` for exact comparison against literal
triangle prefixes, finite sample-tail enumeration, marked-interval
charge checks, and a no-empty-cell projection stress fixture.
No benchmark, Lean proof, or remote change.
