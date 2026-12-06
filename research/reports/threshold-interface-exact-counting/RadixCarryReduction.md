# An input-preserving exact radix reduction for arbitrary threshold tops

**Status.** An exact disjoint reduction, not a faster algorithm for its target.
The bottom threshold gates are unrestricted. The compiler does not solve
unrestricted THR∘THR #SAT, imply any new circuit lower bound on its own,
or resolve P versus NP. This note records a constrained subproblem for a
possible exact-counting backend. No priority claim.

## Statement

Let b_1(x),...,b_m(x) be Boolean predicates, and let the coefficients w_i
and threshold t be binary integers of at most h bits (including signs).
There is a deterministic, polynomial-time compiler for
`[Σ_i w_i b_i(x) ≥ t]` into a disjoint union of O(h+log(m+2)+1)
predicates, each a conjunction of polynomially many *disequalities* on
nonnegative small-weight sums of the original predicates or their complements.
It adds no input variables, queries no individual assignments, and handles
ties exactly. Thus the number of input assignments is the sum of the counts
for the conjunctions, with no inclusion-exclusion and no witness multiplicity.
All the conjunctions use a common ordered sequence of score registers and
only inspect single sites or two consecutive sites. Packed disequality weights
are O((m+1)^3); weights can be replaced by repetitions and exact-cardinality
tests at polynomial cost. A constant number of arbitrary top tests joined by
AND has the corresponding count-preserving compiler via products of disjoint
branches. Negation uses the integer complement threshold before compilation.

## Construction

1. Replace each negative-weight term -u b_i by u(1-b_i)-u, and shift t
   by Σ_{w_i<0}|w_i|. Call the new nonnegative weight total U and the new
   threshold T. The cases T≤0 and T>U are constant. Otherwise let B be
   the smallest power of two above m+1 and choose L minimally with H=B^L>U.
   For S=Σ_i |w_i| y_i, acceptance is exactly S+H-T≥H.
2. Write the nonnegative weights and the offset H-T in radix B, and call
   the raw sum at site j, including the offset digit, s_j. Each
   0≤s_j<(m+1)B. Let c_0=0 and c_{j+1}=floor((s_j+c_j)/B).
   Standard digit telescoping identifies c_L=floor((S+H-T)/H).
   Inductively c_j≤m+1<B; write a_j=floor(s_j/B), r_j=s_j mod B.
   Hence c_{j+1}=a_j+e_j with e_j∈{0,1}.
3. Set a_{-1}=e_{-1}=0. At site j the exact bit recurrence is
   e_j=G_j OR (P_j AND e_{j-1}), where
   G_j is r_j+a_{j-1}≥B and P_j is r_j+a_{j-1}=B-1.
   They are disjoint. The bit is on iff there is a unique last generator
   j followed exclusively by propagators. Therefore one acceptance branch
   is a_{L-1}>0. The other L branches require a_{L-1}=0, generator at
   their chosen index, and propagation at every subsequent index. These
   branches are mutually exclusive and exhaustive on accepted inputs.
4. Set M=(m+1)B, s_{-1}=0, and use packed code s_j+M s_{j-1}.
   This uniquely represents the adjacent scores in [0,M)^2. A local
   condition is the conjunction of `code ≠ d` over its forbidden codes.
   No variable carry or quotient witness is introduced. Single-site
   conditions use s_j directly. The code weights are at most (M+1)(B-1).
   Move constant offsets to the RHS; omit tests with unreachable RHS if
   useful, though this is not needed. Enumerating all code-table entries
   costs O(L²M²) tests across the branches, and writing their m coefficients
   adds another polynomial factor. The bottom predicates stay unchanged.

## Where a speedup would have to come from

A counting algorithm for these common-register local exclusions in
2^n/n^{ω(1)} time on polynomial-size input would transfer that saving,
since the compiler preserves n and loses only a polynomial factor. The
same statement applies to deciding the counts are positive, with a decision
backend. Standard AND of bottom THRs is not this backend: a score is a sum
of *outputs* of THRs, not an affine form on the original x. Even one weighted
equal-score test may involve essentially all the bottom gates. Modulo a
fixed modulus does not preserve lift-to-integer disequality. The path is
in the **digit register indices**, not a small-width decomposition of the
original variables. Independent digit histograms do not supply even the
adjacent joint events, and adjacent marginals do not in general supply an
intersection of all propagation tests. A useful next goal is a joint
exclusion counter that exploits the fact that each clause uses the same
two scalar code inputs for its register boundary.

For comparison, Williams' ACC∘THR #SAT theorem handles sparse bit-column
weights directly: if each binary position has at most polylog(n) nonzero
weight occurrences, assign each position's occurrences to slots independently.
The total is a sum of polylog(n) binary words, and iterated addition of
that many words is in AC0. This is a known-tool consequence, not an
unrestricted solution. The radix reduction above imposes no sparsity;
it isolates where the difficult counting moves.

## Primary precedents and checks

- [Chen, *Toward Super-Polynomial Size Lower Bounds for Depth-Two Threshold
  Circuits*, arXiv:1805.10698](https://arxiv.org/abs/1805.10698), structural
  reductions via disjoint OR and exact/majority gates. These are stronger
  routes for some target models; they do not make the local-exclusion
  counting subproblem free. The point here is the adjacent carry structure
  and polynomial small coefficients without new inputs, not weight
  reduction or disjoint OR in general.
- [Williams, *New Algorithms and Lower Bounds for Circuits With Linear
  Threshold Gates*](https://theoryofcomputing.org/articles/v014a017/),
  Theorems 1.2 and 1.4, for the exact ACC∘THR counting and ILP contexts.
- [Barrington's primary course notes on polylogarithmic counting and
  iterated addition](https://people.cs.umass.edu/~barrington/cs741s04/).
  Web literature check Dec. 4; actual Google verification and priority
  determination not performed.

Run `node radix-carry-replay.cjs` and `lean RadixCarry.lean`. The first
replay covers 1,569 signed fixtures, 211,140 Boolean feature assignments,
4,653,196 digit sites, 2,234,492 propagate events and 1,015 threshold ties.
A separate compilation check runs literal affine bottom gates on 110
circuits and 8,196 inputs (2,139 threshold ties), builds compiled pair-code
tables, and verifies each branch count and their disjoint sum. The Lean
kernel checks the local Boolean carry recurrence, the disjoint branch
count identity and injective code decoding. The end-to-end compiler and
complexity transfer are written proofs, not Lean theorems.

### All proper register marginals can agree while #SAT differs

For every r≥2 there are two explicit circuits on r input bits with O(r)
bottom affine threshold gates, identical weights and threshold, and r+1
varying raw digit registers. They have identical joint raw-score histograms
on every proper subset of those registers, yet their exact acceptance
counts are zero and one. The omitted dependence really can occur on the
compiler's output; this is not an arbitrary synthetic register distribution.

Use r literal outputs x_1,...,x_r and let Hamming weight be h(x).
At the last register generate u(x) equal to the indicator that h(x) has
a chosen parity. For each of K=floor(r/2)+1 target values k of that parity
(use impossible k>r for padding), two ordinary bottom threshold gates
`[h≥k]` and `[h≤k]` sum to `1+[h=k]`. Thus their sum is K+u,
with the same 2K coefficients in both circuits. There are also two constant
one bottom gates. Use B as in the compiler for m=r+2+2K gates and L=r+3.
The first constant gate has digits 1 at site 0, B−1 at site 1, B−2 at
sites 2 through L−2, and 0 at the last site. The second has digit 1 at
site 1 only. Weight each x_i at site i+1 and each of the 2K last-register
gates at site L−1 by the appropriate power of B. Take offset H−T
with digits B−1 at sites 0 through L−2 and B−3−K at the last site
(all nonnegative, since B>m+1). The compiler's choice of L holds. The highest digit contribution
is exactly 2K B^{L−1}, and the sum of all remaining weight is less
than 2 B^{L−1}: at each lower site at most B is contributed and the
geometric sum is below 2 B^{L−1}. So total is below (2K+2) B^{L−1}<B^L.

The raw trace is B, 2B−1, then 2B−3+x_i, then B−3+u. Site 1
generates, subsequent sites propagate iff their input bit is 1 and
otherwise kill, and the terminal quotient is zero. Acceptance is
exactly x_1...x_r u. Under all 2^r inputs the variable trace
(x_1,...,x_r,u) is uniform on one of the two parity classes of the
(r+1)-cube, so each proper marginal is identical. The accepted
all-ones trace belongs to precisely one class. This disproves any
method restricted to such marginals, not a general algorithm that
can read the given gates. Tested orders r=2 through 12, all 16,376
literal assignments across both circuits, and 98,300 deletion-histogram
buckets. The r=2 literal carry and its two-site marginals also check in Lean.

