# Seven exact active words for Hall-clause rook release

This note concerns one precommitted certified minimal grant and one ideal,
genuine local reply per trustee to a private legitimate collector. It is
not a new cryptographic primitive or a production release protocol.

## 1. Model

In the 8×8 fixture, every placement G of seven nonattacking rooks must
reconstruct. A protected stale coalition is contained in the union of
four unacknowledged parallel lines, one fault line, and one cell (parallel
promise). The broader minority-one promise allows at most one of the
four unacknowledged lines to be perpendicular to the others; the other
fault/spill budgets are unchanged. "Protected" is downward closed.
Both setups from the Hall-frontier note are assumed: for each orientation
and for every deletion set D of admitted sizes (parallel: {1}; broader:
{0,2}), the system holds a Shamir clause with threshold 7−|D| over the
distinct surviving groups, replicating within each group. Explicitly, a
column-deletion clause gives one replica of each row evaluation to each cell
in that row outside D; transpose for the other orientation. No need to
change or correlate the existing shares. The gate secret K is the sum of
the clause secrets. The fixture holds 14 or 44 field elements per trustee,
respectively. ACK counting and state-erasure rules are not replaced.

Use a field with enough distinct nonzero evaluation points. Each independent
clause has random coefficients and is independent of all other clauses;
an equivalent sharing of a supplied fixed K samples mask constants uniformly
subject to summing to K, with independent higher coefficients. If the stale
view misses threshold in any clause, the gate mask is exactly uniform
conditioned on that coalition's full state in the independent experiment
(and the stale view is independent of supplied K in the fixed-K experiment).
Thus any deterministic projection of those states stays private. This is
statistical privacy against arbitrary computation on a classical view.

The public query (record, attempt, collector and exact canonical G) is
precommitted without secret leakage and authenticated by an ideal control
plane. The collector is not stale or under coercion. The one-shot data cost
counts incoming raw reply payload only, with no private key-correlated
setup at the collector, no adaptive retransmission, no uncounted data-bearing
auxiliary channel or timing. Replies from outside a protected lifetime view
are not public. If an observer acquires them, the model must charge those
trustees to the exposure union before applying privacy. New attempts get
fresh independent sharing. No privacy is claimed for someone given all
valid replies or against coherent private-state access.

## 2. Local projection

For each clause j let t_j be its threshold and deterministically pick
t_j members of G with distinct surviving locators (e.g. the first
in canonical order). Such a set exists: deleting d columns discards at
most d of the rooks, and the surviving rooks have distinct row locators.
The transposed case is identical. For trustee i define w_ji to be its
public interpolation weight at zero, or zero if it is not a selected
participant in that clause. Write S_ji for the local evaluation whenever
the weight is nonzero. Trustee i sends precisely one element

    M_i(G) = sum_j w_ji S_ji.

An absent slot contributes zero. The collector sums these messages, which
equals sum_j (sum_i w_ji S_ji) = sum_j K_j = K. This is also the ordinary
authorized reconstruction vector of a linear sharing, partitioned by
trustee. Grouping computation at the source rather than applying it after
shipping raw clause evaluations is the entire compiler. It does not require
joint random masks, ramp coding, or another setup round.

| Promise | Existing setup per trustee | Raw clause-by-clause grant | Compiled grant |
| --- | ---: | ---: | ---: |
| Parallel | 14 field words | 2(8·6) = 96 | 7 |
| Minority-one | 44 field words | 2(7+28·5) = 294 | 7 |

For 256-bit field words, compiled raw traffic is 224 bytes versus 3,072
and 9,408. This is not a comparison against an optimized wire baseline:
the same local linear compiler is a natural implementation of either
existing setup. It does not lower setup storage, raw evaluations read
across the group, authentication, or measured latency.

The minority-one policy blocks the actual stale example of three whole
rows, two whole columns, and one outside cell (three unacknowledged rows,
one unacknowledged column, another faulty column, one spill). The parallel
policy does not have that promise and its full states authorize the example.
Both underlying setups still admit three whole rows plus three whole columns,
a nonmatching coalition of matching number 6: deleting d columns removes
at most d of its three whole columns, so at least one remains for d=0,1,2,
and reaches all eight active row groups. Transpose does the same. Public
validation of a grant can refuse such a requested response pattern; it
cannot make that coalition's full shares private.

## 3. Exact lower on a named grant, and a bound with extras

Write L=H(K)>0. Take a fixed exact grant G and fix its independent public
metadata. For each i in G, F=G−{i} is a protected parallel stale coalition:
put four of its distinct rows in unacknowledged lines, the fifth in the
fault line, and the sixth cell in spill. Hence K is independent of the
other six trustees' messages. Adding the seventh recovers K, so

    L = I(K; M_i | M_(G−{i})) ≤ H(M_i).

This proves ≥7 L total bits of payload capacities by summation, achieved
for uniform field K. No linearity, raw-share reconstruction requirement,
or threshold partition assumption is needed for the converse. Private reply
randomness or fresh key-independent correlated coins can be included in
trustee state, provided stale-state privacy includes those coins. Shared
secret-dependent helper messages must be counted or explicitly change the
model. One exact grant has no redundancy: deleting a trustee leaves a
perfectly private view. Nor can a one-shot decoder guarantee correction of
one arbitrary wrong genuine-identity reply: privacy of the other six gives
the same six-message vector in two positive-probability worlds with distinct
K; the seventh differs by correctness, so the first world can be made
indistinguishable from the second by replacing just that message. A signature
that authenticates the worker (rather than the correct computation) does
not address this issue. These converse statements do not cover a verifier
with additional trustworthy share-dependent state.

For a fixed larger response set A, the same reasoning gives
sum_{i in A−F} H(M_i) ≥ L for every protected F. This finite fractional
cover is a converse, not an achievability result. For A an eight-rook
matching, for every six of its members use the same budget, so the symmetric
converse gives at least 4L in aggregate. For A the entire 8×8 roster, select
F uniformly as five whole parallel rows (four unacknowledged, one exposed)
and one cell outside. Each of 64 cells is omitted from F with probability
23/64, implying at least (64/23)L. These bounds are both sharp with optional static setup, and neither
requires changing the minimum-grant Hall layer:

1. **Named eight-rook grant, exact 4L.** Preprocess a distinct 6-private
   8-reconstruction ramp for each complete rook matching. Split K into
   two field-symbol columns in each lane and use those as the top two
   coefficients of a degree-at-most-seven polynomial with six independent
   uniform low coefficients. Give each member one evaluation. Every
   matching intersects any protected F in at most six cells: five whole
   lines account for at most five, then one spill. Every eight-rook
   grant can therefore use its own two-symbol ramp. There are 8! such
   matchings, and each trustee belongs to 7!=5,040. This adds 5,040
   half-secret response slots (~2,520 secret lengths at each trustee),
   not a compact improvement on the Hall setup. An arbitrary eight-rook
   grant with one dropout no longer attains 4L; the preexisting seven-
   trustee option is still available and costs 7L when explicitly chosen.
2. **All 64 trustees, exact (64/23)L.** Add one 41-private 64-
   reconstruction ramp: the top 23 coefficients of degree-at-most-63
   polynomial hold the secret block and 41 uniform low coefficients
   protect it. Any five lines and spill contain at most 41 cells in
   either promise. One additional share of size L/23 per trustee
   attains the lower bound. It requires all 64 responses; this branch
   has no erasure robustness under its own response budget. This is a
   small setup increment with a large extra-respondent requirement.

For an a-private polynomial ramp with distinct evaluations, any ≤a
outputs remain uniform given K: the matrix of the first m low-degree
coefficients on m distinct evaluation points is invertible. All expected
responses recover by interpolation. Run the Hall setup and each added
ramp with independent randomness conditional on the same K. For any
protected F, the joint distribution of all its setup layers factors
given K and every factor is constant in K, so the joint state is private.
In particular the 8-rook ramps cannot be viewed as independent masks
of different payloads, but conditional independence suffices. The exact
fractional traffic endpoints refer to a secret block of compatible
length (e.g. 46 base-field symbols over a field with >64 elements); they
do not make implicit padding claims for a 256-bit key. No replay or
simultaneous disclosure to outsiders is authorized by layering.

## 4. Why roster-independent one-word answers cannot do this

A context-free one-word answer means one fixed local function f_i(X_i)
suffices for trustee i on *every* named grant that contains i, independent
of roster; the collector may still interpret it using G. For each i let
Y_i be the finite vector of all possible local answer values, indexed by
the relevant named grants, for its state fixed. For private local response
coins, pre-sample the per-grant menus with key-independent coins as part
of the underlying private states in this counterfactual construction.
A genuinely roster-independent randomized response uses the same
one-word function of its pre-sampled state across all rosters; equality
of only marginal answer distributions does not qualify. Protected
coalitions' joint menus are functions of their states and are private.
Authorized sets of these menus reconstruct by selecting the named grant's
coordinate. There is no need to transmit menus to the collector.

For every disjoint pair b,c choose a residual induced P4 on four cells
(a,b,c,d), with b,c its middle edge: use a at c's row in a third column
and d at b's row in that same column. Put a five-rook context C away from
the two residual rows and three residual columns. Each residual edge
with C is a seven-rook grant. Every nonedge pair shares a line, which fits
the one fault-line budget; four context cells fit their own unacknowledged
parallel rows and the fifth is the spill. Smaller independent sets lie
in those nonedge extensions. All are actual protected coalitions, not
merely coalitions of matching number below seven.

Condition on Y_C. Its distribution gives no information about K. On
the four residual menu variables a,b,c,d (denoting their values), the
usual P4 entropy argument gives H(b)+H(c)≥3L; for completeness, all
entropies here condition on Y_C:
* I(a:c|b)≥L since b is private, and both ab and bc recover K.
* I(b:d|ac)≥L since ac is private, and both abc and acd recover K.
* H(bc|ad)≥L since ad is private and abcd recovers K.
Their sum expands to H(c|b)+H(b|a)−H(c|a)+H(c|ad)≤H(bc), by
conditioning reduces entropy and the chain rule. Removing Y_C increases
the individual entropy bounds. Thus no disjoint b,c can both have fixed
one-word answers. Any pairwise-intersecting set of grid cells lies in a
single row or column: if two share only a row, any point outside that row
would have to lie in both distinct columns. Consequently at most eight
trustees can have a single context-free word in any such protocol; at
least 56 need two-word-or-larger context-free state to back their answers,
or must vary their one-word answer functions with the roster. The
bound concerns effective local response state, not transmitted bytes
or privacy of the fictional global menu from the collector.

## 5. Prior and verification scope

Authorized linear reconstruction via public coefficients is standard
monotone-span-program semantics; see [Beimel's original span-program
lower-bound work](https://tidsskrift.dk/brics/article/view/21596).
[Huang–Langberg–Kliewer–Bruck](https://arxiv.org/abs/1505.07515) and
[Bitar–El Rouayheb](https://arxiv.org/abs/1512.02990) give communication
bounds and constructions for threshold privacy/reconstruction with more
than a minimal number of respondents. This note specializes the same
reconstruction and entropy principles to heterogeneous Hall gates and
uses actual stale-minor constraints for roster dependence. Standard graph
entropy background: [Csirmaz–Tardos](https://arxiv.org/abs/1302.4609).
No new primitive, publication priority, exact full matching MSP
complexity, cyber-target result, or deployment recommendation is claimed.

Compile.lean kernel-checks the generic additive rearrangement lemma and
the exact worked arithmetic, not the written entropy/privacy reasoning or
Shamir interpolation theorem. check.py independently exercises
interpolation/projection over a toy field, verifies proper subsets of
sample grants fail, compares both actual/off-promise examples, and checks
the actual P4 embedding for every disjoint pair on the fixture. There
is no live infrastructure validation.
