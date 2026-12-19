# Hasse treedepth does not make exact linear-extension counting FPT

**Written theorem.** If exact linear-extension counting were
fixed-parameter tractable in the treedepth of the undirected Hasse
graph, then FPT = W[1]. The same conclusion holds if the parameter
also includes the height of the poset. The reduction is an
FPT Turing reduction from Equitable Coloring with source parameter
treedepth plus number of colors. This is not a claim of #W[1]
completeness or a parsimonious reduction.

[Eiben–Ganian–Kangas–Ordyniak, ESA 2016, §5](https://doi.org/10.4230/LIPIcs.ESA.2016.39)
ask about treedepth and vertex-cover parameters after their negative
result for Hasse treewidth. Their reduction uses long chains whose
lengths increase with the input. Here a local substitution removes
those long chains without changing the nonvanishing test modulo the
chosen prime. It gives a negative answer for Hasse treedepth; this
does not apply to treedepth of the comparability graph. The separate
[Hasse vertex-cover draft](https://github.com/derekblair/math-proofs/pull/187)
concerns a positive algorithm for that different parameter.

## Source and exact modular transfer

Use the W[1]-hardness of Equitable Coloring parameterized by source
graph treedepth d plus number of colors r. This strengthening of
[Fellows et al.](https://sites.cs.ucsb.edu/~daniello/papers/EqColoring.pdf)
is recorded explicitly by
[Belmonte et al., ESA 2020, Appendix A](https://doi.org/10.4230/LIPIcs.ESA.2020.14);
see also [Gomes–Guedes–dos Santos, §1](https://arxiv.org/abs/1911.03297).
Assume r divides n=|V(G)| after adding a disjoint clique on
q=(-n mod r) vertices if necessary. Its q vertices must receive
distinct colors. In a forward equitable coloring give those vertices
the colors whose classes are deficient; in reverse deleting the
clique changes each color size by at most one. This padding raises
source treedepth to at most max(d,r−1).

Apply the construction P(G,r,p) in §3 of Eiben et al. for each prime
in their polynomial query interval. Their Claims 14–15 give the
following black-box implication: G has an equitable r-coloring iff
at least one of these primes p has e(P(G,r,p)) nonzero modulo p,
where e counts extensions. We do not alter the underlying counting
argument or require any properties of the prime outside those claims.

The constructed order has r+4 global anchor elements, r+2 long
sticks, r color-class flowers, one vertex flower for each source
vertex, and one edge flower for each source edge. Each stick is a
chain of p−1 elements strictly between consecutive anchors. A
flower stalk is a chain of p−b elements between consecutive anchors,
and all its elements are below its own petals. Its only direct
incoming outside attachment is the level's lower anchor. The
non-anchor comparisons among petals are the color-to-vertex
relations v_i < v^i and the vertex-to-edge relations
u^i < e_(i,j), v^j < e_(i,j). Anchor conditions on petals, including
the forbidden same-color edge petals, remain unchanged.

Every full stick and every full stalk is a module: any outside
element has the same relation to the whole chain. To see this at the
level of generators, the only external paths entering a stick or
stalk arrive from the lower anchor at the first element, and every
external path leaving it leaves at the last element. All intermediate
relations are their transitive consequences. Thus replacing one chain
by an equal-sized order with the same external relations changes
the number of extensions by the number of internal orders of the
replacement. More explicitly, every extension is uniquely the
word of module occurrences and an internal extension for each
module; singletons stand for the remaining labels. Equal module sizes
preserve the valid type words, where every type must be entirely
before each type that succeeds it in the quotient. Conversely
reading that word with the next label of each internal extension
reconstructs a unique full extension. This is the standard
[modular factorization](https://arxiv.org/abs/2601.14482), Lemma 4.2.

Make the following replacements:
- Replace every stick by an antichain of the same p−1 elements
  between its two anchors.
- Replace a stalk of m=p−b elements by one top gate above m−1
  incomparable lower leaves, still between the anchors and before all
  its own petals. For m=1 just retain the top gate.

The new poset P' satisfies e(P')=F e(P(G,r,p)), where
F is the product of all (p−1)! stick counts and all (p−b−1)!
stalk counts. All factorial arguments are strictly less than p,
so F is a unit modulo p. The new queries therefore give exactly the
same zero/nonzero answers modulo p. In particular one need not
estimate e(P(G,r,p)) or divide by an unknown factor.

## Explicit treedepth bound

A rooted forest witnesses treedepth when each underlying graph edge
has endpoints related as ancestor and descendant. Use the generating
DAG for P', not all transitive comparisons: every Hasse edge of its
reachability order is a generating edge, because any directed path
with an intermediate vertex witnesses that the ordered pair is not a
cover. It suffices to cover the generators below, even if some are
redundant.

Put all global anchors and the r color-class stalk tops on a single
root chain of length 2r+4. In a witnessing depth-d forest of the
source graph, replace each source vertex v by a chain of its r
upper petals v^1,...,v^r. Attach a child chain below the bottom of
its original parent's chain, and put source roots below the global
chain. The rest of the assignment is:

- A lower color petal v_i is a child of v^i in the forest. Its other
  generating incidences are with the global chain.
- The top of a vertex stalk is a child of the last v^i in its
  chain; that stalk's leaves are the top's children. Every upper
  petal is an ancestor of the stalk top.
- For a source edge uv, the top of its edge stalk is a child of the
  deeper endpoint's last upper petal. Both endpoint chains are
  ancestors of this top, since u and v are comparable in the
  witnessing source forest. Attach every petal of the edge flower
  and every leaf of its stalk as a child of this top.
- Place each stick vertex and each color-stalk leaf immediately
  below the global chain.

Each non-anchor generator is now either within an ancestor chain,
between a stalk and its petals, or from one of the two endpoint
chains to the corresponding edge petal. This covers every case,
including the color-to-vertex relation v_i < v^i; the witnessing
forest's direction need not agree with the poset direction.
All anchor guards are covered by the global chain. No edge petals
are comparable to each other, so they require no longer chain.
The resulting bound is

    td(Hasse(P')) ≤ 2r+6 + r d.

No use of the source forest is required to construct the oracle
input. If a witness is needed as part of the input, a standard FPT
treedepth algorithm supplies it. The bound is independent of p and
the size of G. The poset itself also has height at most 3r+11:
a directed path uses at most r+4 anchors, at most two nonpetal
vertices inside each of r+2 bands of replacements, and at most
three petals (one each from the color, vertex and edge layers).
A chain of the reachability order can be expanded into a directed
path, so the same height bound applies to all chains.

The size and number of queries remain polynomial, and each query
has both required parameters bounded by the hard source parameters.
This is the claimed FPT Turing reduction.

## Corollary with order dimension

The same hardness holds for the combined parameter consisting of
Hasse treedepth, poset height and order dimension.
[Joret et al.](https://arxiv.org/abs/1301.5271) bound dimension
by a function of height and Hasse treewidth, and Hasse treewidth is
at most Hasse treedepth minus one for nonempty graphs.
Our query family therefore has all three parameters bounded in
terms of the hard source parameters. This is not a claim with a
fixed numerical dimension, nor does it provide a realizer.

## Verification and limits

The structural replay reconstructs the original and modified
DAGs on 54 prime-range inputs, up to 7,680 labels, and checks every
explicit generator against the displayed elimination forest, the
poset height, and the equal-size module quotient. The separate
exact ideal recurrence checks the multiplier and original residue
formula on four small prime-range instances without listing their
extensions. It includes a yes-instance with residue zero at one
prime and nonzero at another, exercising the significance of the
prime search. The prime-counting
argument is inherited from the cited theorem, not rerun as a new
assumption. Supporting Lean checks are identified separately from
the full reduction. In particular, the 2016 modular-prime
reduction and parameterized complexity class implications are not
formalized in Lean here. No claim about feedback vertex set follows:
the dense edge-petal gadgets can still contain cycles after the
global anchors are removed. Indexed primary sources were screened;
the direct Google endpoint did not load, so no priority claim is made.

Run the standalone checks from the repository root:

    bash research/reports/2026-11-29-hasse-treedepth-hardness/check.sh

`TreedepthCompressionCount.lean` checks the labelled modular
bijection, equal-size replacement factorization, chain/antichain/star
internal counts, and nonvanishing factorials modulo a prime.
`TreedepthCompressionForest.lean` checks Hasse containment in the
generators, finite forest parent-path recovery, and the sharp depth
certificate under the actual generator attachment conditions stated
in the proof. The concrete instance construction is independently
replayed; the complete source hardness theorem and complexity-theoretic
reduction are not a single Lean theorem.

The subsequent Lean bundle puts the complete typed compressed arc list
under the sharp elimination-forest certificate. It also verifies a
strict topological rank on every actual arc and the resulting
`3r+11` chain bound, the exact query cardinal and polynomial bound,
and the equivalence of the full existential prime-query tests under
modular scaling. Separate lemmas prove the original reduction's
stick multinomial divisibility obstruction, the surviving multinomial
residue, and the bijection from normalized surviving lower/upper/edge
selections to exactly balanced proper colorings. These are supporting
theorems, not a formal proof of the original band decomposition for
every linear extension, its configuration residues, the query-prime
existence or the W[1] class reduction.

`TreedepthPrimeExistence` gives a checked polynomial-window
replacement for the prime search fact: a positive integer at most
D!·2^D has a nondividing prime in (D,(32(D+1))^4]. Thus even without
using the sharper published interval, the written reduction can use
the published residue identity at any sufficiently large prime and
a polynomially bounded list of primes. Lean verifies the number
theory and does not formalize prime enumeration complexity.

A separate [counting-hardness draft](https://github.com/derekblair/math-proofs/pull/194) gives a stronger independent clique reduction. The present draft retains the shorter Equitable Coloring transfer and its own explicit construction and formal checks.
