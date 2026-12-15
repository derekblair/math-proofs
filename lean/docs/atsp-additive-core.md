# Structured-core directed TSP

[Preprint](../../preprints/atsp-additive-core/paper.pdf) · [Verification](../../VERIFY-181.md) · [Library](../MathProofs/ATSPCore.lean) · [Audit](../ATSPCoreAudit.lean) · [Original reports](../../research/reports/2026-11-29-additive-core-tsp/README.md)

Import `MathProofs.ATSPCore` and use the namespace `ATSPCore`. The formal results establish equivalences for signed integer cost thresholds, a recognition search, a finite-state recurrence and several quantitative bounds. **The polynomial-space algorithm with the advertised running time still needs a formal proof.**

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

- [Word](../MathProofs/ATSPCore/Word.lean) and [Midpoint](../MathProofs/ATSPCore/Midpoint.lean) abstract a word as a permutation and a run of a weighted finite-state machine. `Word.correct` compares the computed answer to literal runs when the word size is at most $2^k$. `Word.calls_bound` gives $4^q(1+4R)^k$ for the branching recurrence on $q$ letters and $R$ states. The packed-path encoding and the streamed implementation of subset minima are separate obligations.
- [Enumeration](../MathProofs/ATSPCore/Enumeration.lean) bounds the product of the three physical binomial choices and $4^{m+s}$ for a fixed $(d,s)$. `branch_tilt` permits any positive rational tilt. `plain`, `depth_one`, `last_tilt` and `proportion` reduce uniform bounds to exact rational comparisons.
- [Rates](../MathProofs/ATSPCore/Rates.lean) covers the three plain and two depth-one thresholds before overhead. These bounds are on the displayed product. Deriving them as time bounds on a program requires the cost analysis in the paper.

The [original six modules](../../research/reports/2026-11-29-additive-core-tsp/) remain separate supporting calculations. They are audited independently of the library.
