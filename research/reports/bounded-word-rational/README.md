# Every rational stretched exponent in minimum NFA ambiguity

**Theorem.** Fix integers `1 ≤ p < r`. There is a single-initial-state ordinary
binary nondeterministic finite automaton with no ε moves or parallel transitions
that accepts some word of every sufficiently large length n. For its least
positive number of accepting runs at length n, denoted F(n),

```text
log₂ F(n) = n^(p/r) + O_{p,r}(n^((p−1)/r) log n).
```

The endpoint p/r = 1 is realized by one initial state, two accepting states and,
on 0, two next states from each of these three states (the next states are the
two accepting ones). The exponent 0 can be realized with constant run count 2
at positive lengths. This is a realization theorem, not a classification of
minimum ambiguity growth rates. For p=1 the separate reciprocal-exponent
construction in this PR has the stronger second-order term.

## The automaton's count for a word

An encoding describes a finite ordered tree of height exactly r, all leaves at
depth r and all internal nodes of positive arity. Let a be the leaf token.
The height-1 language is a^+; height j≥2 is (L_{j−1} b_j)^+.
Every word of L_r has a unique recursive parse since b_j occurs in no child
word at height j−1. Use the binary prefix code a↦0, b_j↦1^(j−1)0.

For each p-subset S of depths of internal nodes (numbered 1,…,r from the root),
define C_S recursively. Once there are no selected depths remaining, a whole
subtree has value 2. Otherwise, at a selected depth take the product of child
values; at an unselected depth take their sum. Take the total Σ_S C_S.

This is an exact run count, not an idealized optimization operation. A
nonselected node under active evaluation chooses one child to score, consuming
the other blocks unambiguously and with unit weight; a selected node scores
every child. In natural-weight rational expressions, use
`(scoring-child · delimiter)^+` in the latter case and
`(plain-block)^* · (scoring-child · delimiter) · (plain-block)^*`
in the former. At the bottom a selected node is the nonempty iteration of
one a with weight two. All repetitions have nonnullable factors. Alternatives
over S add. The usual finite ε-fragment construction has an acyclic ε subgraph:
each ε edge returning to a repeated fragment's start requires traversing
a nonnullable fragment to form a cycle, and all the other ε links follow the
recursively concatenated alternatives forward. Compute weighted ε-closures and
move all final ε suffix multiplicities to the last letter (a copy moves to a
terminal sink, with no continuation). No empty string is accepted. Finally
replace any weight w into v by a choice of w distinct copies of v with the same
outgoing behavior. Implement codewords with a shared prefix trie for each
source copy and only allow the inter-token states to be final. The prefix code
gives a unique decoding and yields exactly the same number of ordinary runs.

## Lower bound applies to every unbalanced tree

For a subset S of depths, let A_S be the largest number of retained terminal
leaves after keeping all children at selected depths and keeping just one
child at every other depth (choices are independent at distinct nodes).
A_S obeys sum at selected depths, maximum otherwise, and value 1 at each
leaf. Directly, C_S ≥ 2^A_S: a product adds the exponents and a sum is at
least its largest summand.

Consider any prefix of the tree through depth d, and pick a uniform random
node at depth d. Each internal node v in this prefix has a child distribution
proportional to the number of depth-d descendants. Let h_j be the expected
base-2 conditional entropy of the child at depth j, conditional on the
preceding path. Then Σ_{j≤d} h_j = log₂ N_d, where N_d is the number of nodes
at depth d. This is also just telescoping: along a path the product of the
conditional probabilities is 1/N_d. For any subset U⊆{1,…,d},

```text
log₂ A_U(prefix) ≥ Σ_{j∈U} h_j.
```

Induct from the leaves. At an unselected node a maximum bounds a weighted
mean of the children's logarithms. At a selected node the extra contribution
is its child entropy: log₂ Σ_i a_i ≥ Σ_i q_i log₂ a_i − Σ_i q_i log₂ q_i
for the child probabilities q_i, by the log-sum inequality.
Lean verifies these two local inequalities and their induction on
positive-arity trees (natural logarithms, equivalent by positive scaling).

For d≥p, average over all p-subsets of the first d depths. A selected depth
is used with probability p/d, so some A_U(prefix) ≥ N_d^(p/d). Extending
a retained prefix to full height without selecting additional depths cannot
decrease its leaf count. For d<p, select all d prefix depths plus any p−d
lower depths; the projection retains at least N_d leaves. Thus for the actual
binary length n and M=log₂ of its run count, N_d ≤ M^(d/p) when d≥p and
N_d ≤ M when d<p. In particular for the number L=N_r of leaves, M≥L^(p/r).
Only internal nodes below the root contribute binary delimiter bits; each
contributes at most r bits and each leaf contributes one. Since p<r,

```text
n = L + O_r(N_1+···+N_{r−1}) = L + O_{p,r}(M^((r−1)/p)).
```

If M≥n^(p/r) the desired lower bound is immediate. Otherwise the delimiter
term is O(n^((r−1)/r)), so the mean-value theorem gives
M ≥ n^(p/r)−O(n^((p−1)/r)). This step is needed for leading constant one;
the naive comparison L≤n≤r²L cannot establish that constant.

## Exact-length upper bound

Let k=⌊n^(1/r)⌋. Give every internal node above the bottom internal level
exactly k children. There are k^(r−1) bottom internal nodes. The delimiter
overhead is then fixed and is O_r(k^(r−1)); divide the remaining n bits
(number of a tokens) as evenly as possible among those bottom nodes.
For all sufficiently large n this gives each bottom node between one and
k+O_r(1) leaves, since n<(k+1)^r. Thus every arity is at most
B=k+O_r(1) and the binary word has length exactly n.

In the logarithm of C_S, a selected node adds the child costs and an
unselected one costs at most max(child costs)+log₂ B. The trailing cost
is exactly 1. Expanding this bound level by level gives at most B^p from
the trailing costs, plus at most r B^(p−1) log₂ B: an unselected depth
with a cost has at most p−1 selected depths above it. Summing over the
constant number of subsets adds at most log₂ binom(r,p) to the log.
Substitute B=n^(1/r)+O_r(1) for the upper bound.

## Evidence and scope

`RationalEntropy.lean` verifies the two local analytic inequalities, the
full tree entropy chain and projection inequalities, the run-count
recurrence lower bound and arbitrary uniform-marginal averaging. It does
not formalize the automaton or binary-length identification, the binomial
subset marginals or the asymptotic theorem end to end.
`rational.py` constructs the literal ε-free binary automata and compares
their exact counts with the recursive tree evaluator. It also verifies
the stronger integer product of all size-k projections on finite test
prefixes. The main argument above is a written, independently reviewed
proof; no claim of priority or of an exhaustive growth classification.
See the sibling reciprocal-exponent note for the related two-level max-plus
statistic of Colcombet, Daviaud and Zuleger and the distinction between
minimum and maximum ambiguity. A direct live Google result page was not
accessible during the check; supplementary indexed primary searches did
not establish priority.
