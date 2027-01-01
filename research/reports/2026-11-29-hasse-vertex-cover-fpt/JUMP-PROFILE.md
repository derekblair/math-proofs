# Exact jump profiles through a Hasse vertex cover

This note reduces several jump problems to the plain exact linear extension
counter in [the companion report](README.md). Let k be the vertex-cover
number of the undirected Hasse graph of an explicitly represented poset P.
The reduction uses 2^{O(k²)} oracle calls, each on a Hasse graph with a
vertex cover of size at most k+1, and polynomial bit work times a function
of k. With the companion written theorem, this gives deterministic FPT
algorithms for the entire jump histogram, the optimum and its multiplicity,
lexicographic rank and unrank at each attained score, and exact uniform
sampling at each attained score. This applies to the Hasse graph, not
arbitrary bounded Hasse treewidth. It is not a new general exponential-time
bound. The general jump-number setting is described by
[László Kozma, SWAT 2020](https://doi.org/10.4230/LIPIcs.SWAT.2020.30);
the companion counter addresses a question from
[ESA 2016](https://doi.org/10.4230/LIPIcs.ESA.2016.39).

## Subset moments

Call a comparable consecutive pair a bump. A bump has to be an
original Hasse arc: a strict intermediate vertex would have to occur
between the endpoints. Fix a vertex cover C of size k. Each bump occupies
a predecessor or successor slot at some label in C, and slots cannot be
shared. Hence any order has at most 2k bumps. A minimum C can be found by
trying successive depth bounds and branching on the two endpoints of an
uncovered edge.

For any forced subset S of Hasse arcs, let N(S) count linear extensions
in which every arc of S appears as a bump. If a vertex has two selected
predecessors or two selected successors, N(S)=0. Otherwise the selected
arcs form directed paths (possibly singleton paths), because the Hasse
graph is acyclic. Contract the paths into blocks; for every original
Hasse arc with distinct endpoint blocks, add its directed image to the
quotient. Arcs internal to a block are already forward in the path order:
the selected directed path witnesses their forward order, and a backward
arc would create a cycle in P. The quotient is allowed to be cyclic even
though P is acyclic; if it is, return zero. If it is acyclic, topological
orders of its blocks and linear extensions counted by N(S) are inverse
by flattening and contracting. Each interblock generator touches a block
containing some original cover vertex. A Hasse arc of the reachability
order has to be one of the generators, so these at most k blocks cover
the quotient Hasse graph.

To enumerate the forced subsets without n^{O(k)} work, type each label
outside C by its incoming and outgoing Hasse neighbors in C. There are
at most 3^k types and permutations within a type preserve all Hasse arcs.
Scan the two slots for each cover vertex in a fixed order. A slot is
empty, refers to a core label, refers to a previously named outside token,
or introduces the first unused token of a given type. Reject nonexistent
arcs, disagreements on two core slots recording the same arc, and
collisions at a predecessor or successor slot (including those of outside
tokens). With canonical first-appearance names, every orbit is represented
once. With r tokens from a type containing m actual labels, the orbit
has (m)_r concrete assignments. A representative quotient gives N(S)
for all of them. This is at most (3^k+O(k))^{2k} patterns.

Set M_s to the sum of N(S) over all s-element forced subsets. An order
with b actual bumps contributes binom(b,s) to M_s; hence the bump count
generating polynomial is precisely sum_s M_s (z−1)^s. For nonempty P,
replace b by n−1−b to obtain the jump histogram. The empty poset has one
order and zero jumps.

## Conditioning, ranking and sampling

To constrain a distinguished first label f, make f a singleton type
if necessary. In each quotient, reject a block containing f unless it
starts at f; then add arcs from that block to all other blocks **before**
testing for cycles. This adds at most one cover vertex in the quotient.
The singleton requirement also applies when counting supersets for the
signed objective below. The empty conditioned event returns zero.

Deleting an ideal prefix leaves an upper set. Its Hasse arcs are exactly
the original Hasse arcs on that suffix, since all labels between two
suffix labels still belong to the suffix. Conditional counts by next label
therefore give exact lexicographic rank and unrank: subtract the known
boundary bump between the prefix's last label and a candidate next label
from the score required of the candidate's suffix. Ignore candidates with
zero count. Draw an unbiased integer rank and unrank it to sample exactly.
With fair random bits, rejection sampling of that integer uses polynomial
expected time.

For incomparable x and y, the original-score histogram conditional on
x preceding y follows from adding the generator x→y. It cannot create
a cycle, and every resulting Hasse arc is either an old Hasse arc or
the new generator. Use C∪{x} as cover and treat x,y as distinguished
labels; only score arcs belonging to the original Hasse graph. An old
arc removed from the new Hasse graph cannot occur consecutively in any
extension of the strengthened order, so ignoring it changes no score.
A comparable pair is trivial. This gives exact pairwise probabilities
conditioned on any attained original score, and can identify the
best-balanced incomparable pair among minimum-jump orders.

## Signed adjacency rewards

Give each original Hasse arc an arbitrary signed binary-integer reward,
collected iff that arc is a bump. The maximum, its exact multiplicity,
and lexicographic ranking and exact uniform sampling of maximizers are FPT
in the same parameter. Negation handles minimization. This does not cover
unrestricted rewards on incomparable consecutive labels. The full
weighted histogram has a different complexity, addressed below.

For each abstract bump pattern P0, pin one concrete collection of outside
representatives by making those labels singleton types. To count extensions
whose **entire** bump set equals this concrete P0, sum
(−1)^{|S|−|P0|} N(S) over S containing P0. Each nonempty set of additional
bumps cancels. Apply the same argument within the first-label event when
requested. The exact multiplicity is independent of the chosen injective
assignment to the tokens in their original types (or their types already
distinguishing f). Discard patterns of zero multiplicity.

Rewards do not occur on arcs between two outside labels. For a fixed
pattern and each outside type, the reward for assigning a label to a
token is therefore the sum of the one or two incident rewards involving
that token and fixed cover vertices. Solve a maximum-weight injection
per type using a subset DP on that type's tokens, streaming the candidate
labels and either skipping a label or assigning it to an unfilled token.
Track both maximum and number of ways at each state. Multiply the
numbers of optimizing assignments across types, and multiply by the fixed
exact extension count. The concrete bump sets from distinct abstract
patterns or assignments cannot overlap. Sum counts over patterns tied
at the global maximum.

To rank maximizing orders, condition on each candidate next label,
optimize the suffix within that event and add the known boundary reward.
Only branches attaining the current maximum contain maximizing
completions. Their exact multiplicities are the lexicographic block
sizes. This needs only polynomially many extra oracle invocations.

## Bounded rewards: the full weighted histogram

If all absolute rewards are at most U, keep each token-subset DP
coefficient by signed score rather than retaining just the maximum.
The score ranges from −2kU to 2kU: at all times at most 2k distinct
arcs can contribute. Convolve the resulting score distributions of the
types, shift by the fixed core-arc total, and scale by the exact-pattern
extension count. Add over disjoint patterns. This is FPT with a polynomial
factor in U and the input length, including unary-encoded rewards
and polynomially bounded rewards. It does not give FPT for unrestricted
binary rewards. The same conditioned counts support ranking at each
attained weighted score in the bounded-reward setting.

## Arithmetic and checks

There are at most 2k extra singleton types in any inclusion–exclusion
call, plus at most a constant number of distinguished labels. Products
of the pattern enumeration bounds still give 2^{O(k²)} oracle calls.
A moment is bounded by n! times the number of forced subsets; the
intermediate integers and signed binary rewards have polynomial bit
length in the explicit input and k. The assignment DP uses at most
2^{2k} states per type per scanned label. Ordinary prefix ranking makes
at most n² conditioned calls to this reduction.

The JavaScript replays independently enumerate literal extensions for
the reference answers and use small subset DP as the quotient oracle.
They cover 1,301 exact full histograms, 935 first-label queries, 3,274
pairwise score-conditioned histograms, 225 signed optima with exact tie
counts, 225 weighted histograms, and 186 signed-optimum rank/unrank checks. These replays are not
used to argue the asymptotic oracle bound. Lean checks the finite
occupied-slot bound and the exact powerset inversion identity. The
complete reduction and the machine-level complexity theorem are not
fully formalized in Lean. Indexed primary sources were screened;
the direct Google search endpoint was not accessible and no priority
claim is made.

## Barrier: an exact arbitrary reward is hard even on disjoint out-stars

There is a sharp distinction between optimizing a signed score and asking
whether a particular binary score occurs. The latter decision problem
is W[1]-hard by Hasse vertex-cover number, even with nonnegative rewards
and when the Hasse graph is a disjoint union of out-stars. The proof
gives an exact multiplicity transfer from counting multicolored cliques.

Reduce from [Multicolored Clique](https://doi.org/10.4230/LIPIcs.SWAT.2026.26).
For t color classes, use r=t+binom(t,2) groups: one for each choice of
a vertex from a color and one for each choice of an edge between a pair
of colors. Label vertices within each color by distinct integers in
[1,L]. Use one base-B digit position for each ordered pair (i,j) of
distinct colors, with B=2L+1. The number for vertex v of color i
has digit id(v) in every location (i,j), zero elsewhere. The number
for an edge uv of colors i,j has digits L−id(u) and L−id(v) in
(i,j) and (j,i), zero elsewhere. The target has all digits equal to L.
Choosing exactly one number from every group puts only two nonzero
eligible summands in each digit, with no carries. Meeting the target
therefore forces both endpoints of each chosen edge to match its
chosen vertices. Conversely a multicolored clique supplies the unique
consistent choice tuple. An empty group can return a fixed no-instance.

Give each group its own poset component with one minimal center and
one leaf per choice above it. Write A for one plus the sum of the
maximum number in every group. The arc to a leaf has reward A plus
the encoded choice number. Each center can give at most one bump.
A score equal to rA plus the encoded target forces exactly one bump
per group: with at most r−1 bumps the maximum is strictly less than
rA. Consequently the preceding digit test applies to exactly those
score-matching extensions. Every certified tuple can be realized by
putting each center immediately before its selected leaf.

In fact, if group i has m_i leaves, the number of extensions for any
fixed tuple is (sum_i m_i)! / prod_i m_i. Contract each selected
center–leaf pair and count orders of the remaining labelled blocks.
Each of the independent size-m_i components requires its selected
block first; there are (m_i−1)! internal permutations. Interleaving
the components gives the formula. Thus dividing the exact-score count
by a known integer recovers the exact clique count. Each Hasse
component has one cover vertex and a nonempty edge set, so the cover
number is exactly r, and the input and binary weight lengths are
polynomial in the source input. Under FPT ≠ W[1], the exact-score
decision problem admits no FPT algorithm even on those stars.

Each score-matching extension already has the minimum unweighted
jump count, so the same hardness holds within the minimum-jump class.
Lean verifies the bonus inequality and the packed digit consistency
identity, not the complete parameterized reduction.

The separate Python replay checks all 4,112 two- and three-color
graphs with two vertices per color, and 17 exact disjoint-star
multiplicities using an independent literal extension recurrence.

## ETH exponent lower bound on disjoint stars

A grouped reduction directly from sparse 3-SAT strengthens the
binary-exact-score lower bound to rule out any
f(k) n^{o(k)} poly(B) bit-time algorithm on disjoint out-stars,
assuming the Exponential Time Hypothesis. Here n is the number of
vertices, k the Hasse vertex-cover number, and B the maximum bit
length of a weight or the target; using explicit input length in place
of n gives the same sublinear-exponent consequence. Hardness holds
even if the eligible extensions must have the minimum unweighted
jump score.

For a 3-CNF with p variables and m=O(p) clauses, fix an integer g.
Partition the variables into g groups and the clauses into g groups,
each as equally as possible. Give each variable group one option for
each truth assignment in that group. Give each clause group one option
for each assignment of slack in {0,1,2} to its clauses. Empty groups
have one empty option. Reserve one base-6 digit per clause. A variable
option contributes the number of satisfied literal occurrences it
owns in that clause. A slack option contributes its designated slack
digit. The target digit is 3 for each clause. Total before carries is
at most 3+2=5, so addition has no carries. A fixed truth assignment
can hit every target digit iff it satisfies every clause; in that case
all slack choices are uniquely determined. This covers clauses of
length less than three and repeated literals as well.

Use the same large bonus above to force one bump from each of the
2g stars. The number of leaves is at most
g·2^{ceil(p/g)} + g·3^{ceil(m/g)}, and the binary lengths are O(m+log g).
The construction takes polynomial time in its output size, and there
are exactly 2g cover vertices. By
[Impagliazzo, Paturi and Zane's sparsification lemma](https://doi.org/10.1006/jcss.2001.1774),
ETH supplies a positive rate below which sparse 3-SAT cannot be
solved. Fix g sufficiently large that both the construction exponent
O(1/g) and the alleged solver exponent o(g)/g are below that rate.
Its f(2g) factor is constant in p, giving the contradiction.
For the minimum-jump class on a disjoint union of stars, a
meet-in-the-middle search choosing one leaf per star gives an
n^{ceil(k/2)} polynomial-bit upper bound. Thus the order of the
power of n is tight under ETH, without a claim about its constant.

The grouped-3-CNF replay checks 420 exact small digit encodings,
12 against actual star extension counts. The exponent argument is
written mathematics, not an ETH theorem formalized in Lean.
