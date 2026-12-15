# Structured-core directed TSP

[Preprint](../../preprints/atsp-additive-core/paper.pdf) · [Verification](../../VERIFY-181.md) · [Library](../MathProofs/ATSPCore.lean) · [Audit](../ATSPCoreAudit.lean) · [Original reports](../../research/reports/2026-11-29-additive-core-tsp/README.md)

Import `MathProofs.ATSPCore` and use the namespace `ATSPCore`. The formal results establish exact optimal costs for every supplied core size and for cores recovered from global factors. **The complete bit-time and polynomial-space analysis is still open in Lean.**

## Main theorems

- [Dispatch](../MathProofs/ATSPCore/Dispatch.lean) defines `Answer` to require an attained minimum when $n>1$ and cost zero otherwise. `dispatch_correct` covers a supplied overlay, `factor_dispatch` takes just the supplied factors on the core, and `recover_spec` checks the search followed by one optimization on the full matrix. The last theorem returns `none` exactly when no core within the deletion budget admits the data.
- [Clamp](../MathProofs/ATSPCore/Clamp.lean) proves that replacing $L$ by $\min(L,n-1)$ preserves the walk test on every subset, including the empty set. `clamped_failure` and `clamped_nodes` transfer the recognition specification and tree bound.
- [Fallback](../MathProofs/ATSPCore/Fallback.lean) chooses an anchor's predecessor, prices a single path with all steps allowed, and adds the closing arc. `Fallback.optimum` needs no core promise. `Fallback.calls` in Dispatch bounds its recursive word calls by $(n-1)4^{n-1}(1+8n)^{\lceil\log_2 n\rceil}$.

## Solver and exact optimum

[Solver](../MathProofs/ATSPCore/Solver.lean) defines `solve` as nested finite minima. [Optimum](../MathProofs/ATSPCore/Optimum.lean) supplies the level count and theorems `plain_minimum` and `solver_minimum`. For a finite nontrivial label type, finite ports and signed costs, `Minimum` requires an actual integer result, a tour attaining that integer, and a lower bound on every tour. The plain theorem needs the off-diagonal `Factors` condition and $p\ge 2m$. The overlay theorem uses a representing overlay without an internal walk of $L+1$ steps and $p>(L+1)m$. The all-core case is included. `solver_recognized` checks the composition after a successful global-factor search.

### From a physical tour to independent subproblems

- [Physical](../MathProofs/ATSPCore/Physical.lean) constructs matching rows $R$ and columns $U$ from a marked permutation. Their two differences identify exits and sinks. The complement of $U$ within the core supplies the suffix set. `physical_cut` proves all three size restrictions by counting labels that cannot start long walks.
- [Routing](../MathProofs/ATSPCore/Routing.lean) and [Witness](../MathProofs/ATSPCore/Witness.lean) follow direct successors and carry information from one port to the next. `pin_tree` needs at most one pinned path per link. `signal_support` retains each link on at most $L+3$ assignment rows including both emitters.
- [Join](../MathProofs/ATSPCore/Join.lean) and [Branches](../MathProofs/ATSPCore/Branches.lean) glue the partial bijections, exclude uncovered cycles, add the charges and transfer the spanning witness. `combine_components` permits arbitrary solutions to the two separate threshold problems. `split_exact` also proves that a tour supplies a branch and both components.

### Pricing the path cover

- [Board](../MathProofs/ATSPCore/Board.lean) and [Peel](../MathProofs/ATSPCore/Peel.lean) remove or restore one row and one column of a rooted partial bijection. The head of each pending path retains its original exit. `finish` proves a free head must reach a sink.
- [Packing](../MathProofs/ATSPCore/Packing.lean) proves `encode`, `decode` and `packed_iff`, including arbitrary signed costs, the empty cover and pin requirements. [Machine](../MathProofs/ATSPCore/Machine.lean) supplies the actual state set with at most $(d+1)(q+1)$ members, the transition and the two boundary states. `Packing.solve_iff` connects the midpoint result to the physical optimization.

### Signed assignment

- [Locks](../MathProofs/ATSPCore/Locks.lean) and [Assignment](../MathProofs/ATSPCore/Assignment.lean) replace the port-copy construction by fixing the target and option of a small set of rows. One emitter per active port and the support of every selected link suffice. All remaining options can be minimized locally. `matching_iff` gives the reduction to a square assignment with missing edges.
- [Dual](../MathProofs/ATSPCore/Dual.lean), [Slack](../MathProofs/ATSPCore/Slack.lean) and [Alternating](../MathProofs/ATSPCore/Alternating.lean) prove the matching certificate, the dual update and re-rooting. [Augment](../MathProofs/ATSPCore/Augment.lean) proves that one plus the number of occupied columns suffices for a search and that the computed answer agrees with perfect-matching feasibility at every threshold. [Magnitude](../MathProofs/ATSPCore/Magnitude.lean) bounds the dual labels through the successive insertions.
- [Guesses](../MathProofs/ATSPCore/Guesses.lean) proves that the enumerations include every required guess. [Work](../MathProofs/ATSPCore/Work.lean) bounds the additional choice counts and connects a sum of recursion counts at a fixed pair of run sizes to the leading branch estimate. The streaming evaluation below avoids enumerating sets of complete permutations.

## Streaming and resources

- [Streaming](../MathProofs/ATSPCore/Streaming.lean) proves equality of the subset and sequence generators with finite minima. `nodes_bound` counts the pruned calls of a fixed-cardinality subset generator. [Flood](../MathProofs/ATSPCore/Flood.lean) replaces the link and spanning predicates by bounded reachability tests.
- [Evaluation](../MathProofs/ATSPCore/Evaluation.lean) combines these generators for the physical cut, port witnesses, pinned rows and midpoint splits. `Stream.optimize_eq` proves exact equality with the finite minima. `Stream.plain_optimum` and `Stream.overlay_optimum` give the two large-core correctness statements.
- [Accounting](../MathProofs/ATSPCore/Accounting.lean) counts calls of the matching and word procedures, retaining duplicate guesses. [Totals](../MathProofs/ATSPCore/Totals.lean) sums over $(d,s)$ and obtains the leading binomial factors times an explicit overhead. [CallRates](../MathProofs/ATSPCore/CallRates.lean) proves `Stream.reported_calls` for all five rates. The sufficient condition `Room` eventually holds for fixed width and whenever $a\lceil\log_2(n+1)\rceil=o(n)$.
- [Frames](../MathProofs/ATSPCore/Frames.lean) bounds the word and subset recursion depth by $1+k(q+2)$ and their combined traversal count by $(2+2q)4^q(1+4R)^k$. Here $q$ is the alphabet size, $R$ the state count and $k$ the level budget.
- [Prices](../MathProofs/ATSPCore/Prices.lean) bounds signed edge prices, word sums and attained tour costs. [History](../MathProofs/ATSPCore/History.lean) traces every boundary scan, including a failed search. [Bits](../MathProofs/ATSPCore/Bits.lean) bounds all dual labels, pair sums and candidate slacks in these scans. For $r$ rows, $u$ columns and table magnitudes at most $2^b$, there are at most $r(u+1)$ scans and all these magnitudes are strictly below $2^{2r(u+1)+u+b+3}$.
- These are mathematical definitions using finite types, predicates, functions and classical choice. The counts and magnitudes do not prove a full bit implementation or the live memory used by such an implementation. The [verification record](../../VERIFY-181.md) separates the remaining resource and variant claims.

## From an assignment to a tour

- [Splice](../MathProofs/ATSPCore/Splice.lean) defines a tour as a successor permutation with no nontrivial invariant cut. `tour_iff_reaches` proves equivalence to reaching every label from every starting point by iterating the successor. `splice_stable` shows that switching two arcs on different cycles introduces no new cuts. `splice_decreases` proves strict progress.
- [Relaxation](../MathProofs/ATSPCore/Relaxation.lean) allows a direct price or a port with separate outgoing and incoming eligibility. `Network.represents` says exactly that every off-diagonal price is the minimum of its available options. `Network.total_swap` and `Network.valid_swap` allow arbitrary signed values and missing entries. `exact_relaxation` equates the tour and connected assignment decisions for every integer threshold. `shifts` proves the row and column correction.
- [Pins](../MathProofs/ATSPCore/Pins.lean) defines `Origin` by following a marked emitter through unmarked outgoing rows. A `Link` terminates at the next marked emitter. `small_witness` extracts at most $|A|-1$ links from a tour with nonempty active port set $A$. `pinned_connected` works for a different assignment retaining these links, the same active set and coverage of every label by a marked segment.
- [Certificates](../MathProofs/ATSPCore/Certificates.lean) proves that a permutation with no factor arc could retain at most $(L+1)m$ labels in a depth-$L$ overlay. `certified_iff` therefore removes the need to assume a nonempty mark set for $p>(L+1)m$. `recognized_iff` composes the recognition result with this equivalence on the full original matrix. `matching_rank` proves the lower bound on pure factor width for a matching of cheap exceptions between two disjoint sets.

## Finding a core when factors are given globally

- [Search](../MathProofs/ATSPCore/Search.lean) uses a finite obstruction that every feasible retained subset must hit by deletion. `found` proves the returned subset fits the budget and satisfies the property. `rejected` proves exact failure. `node_bound` counts the full search tree including siblings skipped after success.
- [Walks](../MathProofs/ATSPCore/Walks.lean) computes sets of starting labels for walks of a specified length. `trace_spec` bounds a witness support even with repeated labels. `clean_spec` and `search_size` prove the obstruction rules and a bound of $(m+1)(L+2)^m$ calls.
- [Recognition](../MathProofs/ATSPCore/Recognition.lean) treats depth at most $L$ as the absence of a directed walk of $L+1$ edges. `Network.admits_iff` eliminates the unknown overlay and its prices. `Network.success` constructs the mandatory overlay at the observed prices and `Network.failure` rules out every solution within budget. This search takes global factors as data.

## Recursion and counting

- [Word](../MathProofs/ATSPCore/Word.lean) and [Midpoint](../MathProofs/ATSPCore/Midpoint.lean) abstract a word as a permutation and a run of a weighted finite-state machine. `Word.correct` compares the computed answer to literal runs when the word size is at most $2^k$. `Word.calls_bound` gives $4^q(1+4R)^k$ for the branching recurrence on $q$ letters and $R$ states. The packed-path encoding uses this result. The streaming version uses the same recurrence.
- [Enumeration](../MathProofs/ATSPCore/Enumeration.lean) bounds the product of the three physical binomial choices and $4^{m+s}$ for a fixed $(d,s)$. `tilt` works over any linearly ordered field, including the reals. `branch_tilt` is the rational specialization. `plain`, `depth_one`, `last_tilt` and `proportion` reduce uniform bounds to exact rational comparisons.
- [Rates](../MathProofs/ATSPCore/Rates.lean) covers the three plain and two depth-one thresholds before overhead. The subsequent call bounds use the slack in these comparisons. Converting the counts to running time requires the cost analysis in the paper.

The [original six modules](../../research/reports/2026-11-29-additive-core-tsp/) remain separate supporting calculations. They are audited independently of the library.
