# Effective rational growth exponents of minimum positive NFA ambiguity

Let A be a fixed epsilon-free NFA with d states, one initial state and no
parallel transitions. Let f(w) be its number of accepting runs. Suppose it
accepts infinitely many words, and define

```text
F(n) = min { f(w) : |w| ≥ n and f(w) > 0 }.
```

**Theorem 1 (rationality).** There is an effectively computable rational
β∈[0,1] such that

```text
Ω_A(n^β) ≤ 1+log₂ F(n) ≤ O_A(n^β log(n+2)).
```

If β=0, the upper bound is O_A(log(n+2)); when β=1 it improves to
O_A(n). Consequently the limit of
`log(1+log₂ F(n))/log n` exists and is rational and computable.
The same result holds after any regular restriction leaving infinitely
many accepted words. This is a **tail minimum**; it does not prove that
the corresponding exponent at every exact accepted length converges.

**Theorem 2 (three exact-length regimes).** There are effectively
computable ultimately periodic sets of lengths B⊆P, up to finite
exceptions. For every sufficiently large length:
* On B, a finite union of fixed-period families supplies a uniformly
  bounded positive number of accepting runs.
* On P∖B, the minimum positive count is at least
  1+floor(n/(3^d−2^d)) and at most O_A(n^(d−1)).
* Outside P, every accepted word has at least exp(Ω_A(n^(1/H))) runs,
  with H at most three times the size of the Boolean transition monoid.

Lengths with no accepted word are not classified as a positive-count
regime. A finite union of languages of the form `x v* y`, v nonempty,
supplies the polynomial witnesses on P. Deciding whether P is infinite
is PSPACE-complete even over a binary alphabet, and also decides β=0
in Theorem 1. The exponent 1/H is a uniform certificate, not a sharp
exponent for the non-polynomial regime.

## A max-plus surrogate for the logarithm of the count

For an accepted word w of length m, let q(w) be the maximum number of
nonoverlapping intervals along one accepting run such that each interval
admits two distinct paths for its substring with the same endpoints as
the run (intervals may touch at an endpoint). Then

```text
2^q(w) ≤ f(w) ≤ d ⋅ Σ_{0≤j≤q(w)} binom(m,j) d^(2j).
```

The lower bound follows by independently choosing either path on each
interval. For the upper bound, take each actual run and greedily start
at its initial position. End the first chunk at the first next position
where its current state can be reached by two paths from its chunk
start on the chunk substring. Repeat from that endpoint; the final
tail never sees a repeated alternative endpoint. Record all chunk-end
positions and states and the final state. For a fixed recorded chunk
and immediate predecessor state at its last step, the path to that
predecessor is unique; otherwise the greedy rule would already have
cut one letter earlier. There are at most d predecessor choices, and
the last letter is a fixed transition for each predecessor. The
tail is unique once its final state is specified. For j cuts, there
are at most binom(m,j)d^(j+1) possible records and at most d^j runs
per record. Greedy chunks are a valid interval packing, so j≤q(w).
This proves the count inequality and
`q(w) ≤ log₂ f(w) ≤ O_A((q(w)+1) log(m+2))`. The logarithmic loss
is needed pointwise for this score: two unary states with selfloops
and one forward transition give n accepting runs on a^n, but q(a^n)=1
for n≥2, as every ambiguous interval must straddle the unique
forward state change.

The q statistic is max-plus recognizable. Use a single-run mode;
optionally start a two-path mode from the current state, with a flag
for whether the states on the two paths have ever differed. Rejoin
at a common state with the flag set, adding weight one. Other
transitions have weight zero. Accept only in the single-run mode
at an original final state. Thus a max-plus run describes one
accepting reference path and an interval packing, and conversely.
For a rejected word, use the score |w| instead, via a deterministic
complement of the support and a disjoint max-plus branch.

[Colcombet–Daviaud–Zuleger, *Size-Change Abstraction and Max-Plus Automata*
(MFCS 2014), Theorem 2](https://www.irif.fr/~colcombe/Publications/MFCS14-colcombet-daviaud-zuleger.pdf)
computes the rational power γ≥1, or ∞, in the asymptotics of the longest
word of score at most K, namely Θ(K^γ); γ=∞ means a bounded score already
has arbitrarily long words. Set β=1/γ. If 0<β<1, the theorem gives a
score lower bound Ω(n^β) on all words of length at least n, and a
score O(n^β) on a witness whose length is between n and O(n).
For the latter, choose K to be a sufficiently large constant times n^β;
the lower and upper bounds on the longest word under K give both ends
of its length interval. For large n it cannot be rejected, since its
score would then equal its length. Apply the two-sided log-count
inequality. If β=1 the same lower bound holds, and the infinite regular
support contains an accepted fixed-period family with bounded length
gaps, giving the matching O(n) log-count upper bound. If β=0, the
words whose score is at most that fixed threshold form a regular
language (track tropical maximum costs rounded up to a fixed overflow
threshold); they give polynomial counts at unbounded lengths. Theorem 2
then supplies a bounded-gap progression with the same property.
Conversely, any such polynomial progression precludes β>0. A regular
restriction is implemented by taking a product with a deterministic
automaton, which does not change the number of runs on permitted words.

## Local idempotent witness and exact polynomial lengths

For a word v, write M(v) for its run-count matrix and E(v) for its
Boolean support. For prefix x and suffix y, let R be the set reachable
after x and L the set able to reach a final state on y. Call a
nonempty v a **good block** for (R,L) when E=E(v) is idempotent,
R E=R, E L=L, U=R∩L is nonempty, and on U there is neither a pair
of mutually reachable distinct states in E nor a diagonal entry of
M(v) at least two. We require *Boolean* idempotence, not clipped
matrix idempotence. A product of arbitrary supported E steps
between live endpoints stays in U: forward stability gives R and
backward stability gives L to every intermediate state.

At good block boundaries, the live state graph has no nontrivial
strong component; a directed cycle with two distinct states would
give mutual edges by idempotence of E. A path through k blocks can
make at most d−1 strict state changes, and every stationary edge has
weight at most one. For any fixed finite collection of blocks with
this same good E and same stable R,L, the numbers of choices of
positions for strict changes, state sequences, and nonstationary
weights yield a polynomial O((k+1)^(d−1)); prefixes and suffixes are
fixed. Positivity for all k follows from support stability at both ends
and U≠∅.

Conversely, take a Simon factorization tree of any accepted word.
One can use height H=3|S| for the Boolean transition monoid S,
following [Kufleitner's height bound](https://arxiv.org/abs/0710.5130).
A word with n letters has a node of degree m≥n^(1/H). For m≥3
all child factors of this node share a Boolean idempotent E.
Drop the first and last child blocks. Every remaining child has the
same surrounding sets R'=RE and L'=EL, where R,L are the original
first and last bounds of the node. These sets are stable and the
live intersection U is nonempty, since the word is accepted.

If E restricted to U has a nontrivial strongly connected component,
idempotence makes it reflexive and complete on that component.
Choose two states in it. The internal m−2 blocks admit at least
2^(m−3) distinct runs with the same chosen endpoints, choosing a
state independently at each internal boundary. The prefix and suffix
connect to the endpoints by liveness. If all live SCCs are singletons
and no internal child is good, each child must have a heavy diagonal.
Pigeonhole at least (m−2)/d such children to a common state, and
concatenate at its selfloop on every child (the support E is common).
There are at least 2^((m−2)/d) complete accepting runs. Thus a
word with no good block has at least
`2^max(0,(n^(1/H)−3)/d)` runs, whether or not some other word has
a good block.

The language W of words containing such a good block at a position
with the proper surrounding (R,L) is regular: use the finite union
of `X_R V_{R,L,E} Y_L`, where the three factors compute the prefix
reachable set, the good-block conditions for E, and the suffix
coreachable set. The good-block test requires only counts clipped at
two, preserved by nonnegative matrix multiplication clipped at two.
For each nonempty V, fix one v₀∈V of length ℓ. For each length residue
modulo ℓ attained by that triple, fix one representative x v y.
Then x v v₀^k y realizes the entire arithmetic progression from that
representative and has polynomial count. Indeed R E=R after x v,
v₀ has the required good block, and x v and y are fixed caps.
Every sufficiently large length represented anywhere in W belongs
to one of these finitely many progressions. Conversely they are
accepted, and for sufficiently large such lengths the words are in W.
This proves the exact-length dichotomy and the finite regular
witness language. The choices of residues and representatives are
effective by the finite automata involved.

## Locating the bounded regime and the linear gap

Use the sibling [live-support graph and neutral-pump proof](../2026-11-29-low-ambiguity-linear-gap/).
Its states (R,L), L⊆R with L nonempty, annotate an accepted word
uniquely. An edge is neutral when each currently live state has
exactly one transition to the next live set. The total viable prefix
count never decreases and increases by at least one for each
nonneutral edge. There are at most N=3^d−2^d graph states.

For each support vertex s on a nonempty neutral loop, choose one
such loop and raise it to the order of its permutation of the live
states. Its fixed nonempty period v_s preserves the entire live
prefix count vector when inserted at s, and leaves the support
path annotation valid. The words admitting a support path through s
form a regular language (require visiting s in the finite support
graph). For each length residue modulo |v_s| attained by this language,
choose one fixed word x y with the visit at the x/y boundary.
Every x v_s^k y has the same positive count. These finitely many
progressions cover all sufficiently large lengths admitting a word
whose support path touches a neutral-loop vertex.

Conversely, at any accepted word not touching such a vertex, each
contiguous neutral segment has length at most N−1, or repetition
inside it would give a neutral loop. Its b nonneutral edges give
n≤b+(b+1)(N−1), hence f(w)≥1+floor(n/N). This proves the linear
gap on all sufficiently large lengths not covered by the bounded
progressions B, with no loss from augmenting the state set by a
modulus. Eventually B⊆P, as the stretched-exponential lower bound
outside P cannot coexist with the fixed bounded counts on B.
An independently generated interactive Neon xhigh analysis motivated
the three-tier refinement; this neutral-support proof gives the
stronger linear lower bound in the middle tier.

## PSPACE

There is a polynomial subsequence iff some good triple exists.
Nondeterministically guess R,L by walking the reachable and reverse
coreachable subset graphs, using one bit per state and a state-count
length bound. Guess a nonempty period by walking the clipped matrix
monoid with at most 3^(d²) elements, storing the matrix and a counter.
A shortest nonempty walk to any reachable clipped matrix is no
longer than that many letters (including a possible return to the
identity). Verify the good criteria explicitly. This is in PSPACE
by NPSPACE=PSPACE.

For hardness, reduce DFA intersection nonemptiness. Accept the shape
w#^k with w binary and k≥1 through one unambiguous baseline. For each
input DFA, a separate branch accepts exactly when it rejects w,
multiplying the path count by two at every input symbol, including
the first symbol and each #. Weighted transitions 2 become two target
clones with identical outgoing behavior. The fresh starting state
dispatches on the first symbol, with no epsilon moves. Use the
fixed binary code 00,01,10 for 0,1,# respectively and private
intermediate prefix states as needed. Invalid encodings have no
accepting runs; valid ones preserve counts exactly. On a valid word
the accepting count is `1 + (# rejecting validators) ⋅ 2^(|w|+k)`.
A common word gives a constant-count progression; if none exists
every accepted word has exponential count in its bit length.
The reduction has polynomial size and proves PSPACE-hardness.

## Evidence and scope

`branch_score.py` directly enumerates literal runs and greedy records
and compares the exact interval score with its finite max-plus machine.
`independent-branch-score.py` supplies a distinct 7,260-case weighted
boundary-run check on 660 automata.
`poly_pump.py` tests the clipped-monoid and stable idempotent predicates
and the reduction's exact counts. Lean checks local product/count
inequalities, the greedy chunk fiber-cardinality bound, and the arithmetic of residue
progressions; the two
theorems, Simon and the MFCS transfer are written, not formalized
end to end. This is a consequence for the **minimum** ordinary run
count, not the classical maximum-ambiguity classification. The
MFCS rationality theorem for a different max-plus statistic is an
essential antecedent. Direct live Google result pages were not
accessible; supplementary indexed primary-source searches did not
establish priority. No assertion of priority.
