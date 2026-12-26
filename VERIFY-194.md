# PR #194 · #W[1]-hardness of counting linear extensions near Hasse star forests

**PARTIAL.** The PR's headline is a written reduction, not a Lean theorem: exact counting of linear extensions is #W[1]-hard under FPT Turing reductions for posets whose Hasse graph is a disjoint union of stars and isolated vertices once $O(k^2)$ supplied anchors are deleted. No pass makes that reduction a Lean theorem. Its **analytic step is checked end to end, unconditionally, for every finite item set**: the ordered-simplex moment of the oracle polynomial equals the signed sum over item subsets (A), $K!\,p^K$ times that sum reduces modulo $p$ to the signed number of conserving subsets (B), the oracle poset has $n=Kp-T+S$ labels with $n!=p^Ku$, $u$ a unit (C), $K!\,n!$ times the moment reduces to $u$ times the signed count (D), the order polytope of the oracle poset has volume equal to the ordered moment over $\prod d$ (F, Fubini's theorem), Stanley's identity $e(P)=n!\,V(\mathcal O(P))$ holds for every finite poset (S), and the one-query residue of the number of linear extensions itself (E) holds with no hypothesis. **Third pass, 20 December 2026: the combinatorial half is checked too.** The network of §1 of the record is defined in Lean from a $k$-partite graph, with the tags, payloads and radices of the record; a subset of its items conserves if and only if it is the subset of a multicolored clique, of $4m+k+1$ items (G); the signed count is $(-1)^{4m+k+1}$ times the number of multicolored cliques (H); and the hypotheses of Theorem E hold for every network, so the number of linear extensions of its query poset is, modulo $p$, $(K!\prod d)^{-1}u$ times that signed count (I). **Fourth pass, 22 December 2026: the reconstruction is checked.** The $k$-partite graph of $k$ labeled copies of a simple graph has $k!$ times as many multicolored cliques as the graph has $k$-cliques (J); explicit radices, polynomial in $k$ and $N$, give a network of every $k$-partite graph, with at most $S^{16}$ items, every size at most $S^{38}$ and the total size at most $S^{54}$ for $S=2(k+1)(N+1)^2$, and query posets with $K=k^2+1$ anchors; and for every simple graph on $n$ vertices there are $k$ distinct primes, each above the prime bound and at most $2^kS^{56}$, whose query posets have fewer than $2^kS^{59}$ labels and whose numbers of linear extensions, decoded through Theorem I, give $k!$ times the number of $k$-cliques by the Chinese remainder lift (K). **What remains written, not checked:** the running time of the reduction — building the queries, finding the primes and computing the lift in FPT time — hence the hardness by Hasse feedback vertex number, treedepth and treewidth itself; the completeness of the interval-star normal form; and the #W[P] upper bound. **Audit finding of the second pass, kept:** the first pass's Theorem E and its Lean hypothesis `VolumeIdentity` carried $\sum d$ where the factor is $\prod d$; each item's root integral contributes $1/d_e$. The smallest fixture has one unit item and cannot distinguish the two. Corrected in Lean, the paper, the README and the proof map. The record was read end to end in the first pass and no error was found in it on paper.

[Paper](preprints/hasse-star-forest-linear-extensions/paper.pdf) · [TeX](preprints/hasse-star-forest-linear-extensions/paper.tex) · [Lean proof map](lean/docs/hasse-star-forest-linear-extensions.md) · [Entry modules](lean/MathProofs/HasseStarForest/StanleyIdentity.lean), [OracleResidue.lean](lean/MathProofs/HasseStarForest/OracleResidue.lean), [CliqueNetworkBijection.lean](lean/MathProofs/HasseStarForest/CliqueNetworkBijection.lean), [CliqueNetworkResidue.lean](lean/MathProofs/HasseStarForest/CliqueNetworkResidue.lean) · [Audit](lean/HasseStarForestAudit.lean) · [Original record](research/reports/2026-11-29-hasse-star-forest-hardness/README.md)

## Tranche 12 update, 22 December 2026

**PARTIAL** at Lean snapshot `0cfc09b6f4`. This section supersedes earlier totals and gap lists.

* `AnchorSkeleton.count` derives the base order and blocks from the original poset and supplied anchors. Keep equality and comparisons witnessed by an intervening anchor, allowing either endpoint as witness. Group by the sets of anchors weakly below and above. There are at most as many groups as labels. The base has an anchor cover and uniform strict comparisons. If every residual cover stays within one group, the block shuffle gives the original extension count from at most $K!$ interval queries with $K+1$ anchors and the local counts. Acyclicity alone does not imply this hypothesis. With covers $a<y$ and $x<y$ only and anchor $a$, the residual edge has unequal signatures.
* `IntervalSchedule` indexes columns, slots and factors with sums and products of finite ranges. `ChainCode.encode_inj` packs three local values (two zeros for unary tests) and the copy index. Positive vertex codes are bounded by $(n+1)^3p$ per colour. `IntervalGraph.queryGraph` now uses these codes and indices. Its residue and both recovery theorems compile with this graph. The graph is still a mathematical definition. In particular, the row construction uses a finset converted to a list without an explicit ordering.
* `moment_tickets` (namespace `HasseStarForest.ForestPieces`) proves that the rational ordered moment of every supplied closed expression reduces to its ticket count for $K+s\le n<p$. Integer endpoint products give coefficient compatibility. The field support is contained in the rational support, so cancellations are harmless. `recover_integrals` recovers $c\le N!$ from the scanned primes given just $c=N!\sum_j I_j$ over the reals, where each $I_j$ integrates the expanded polynomial of a supplied closed expression over the ordered unit simplex. The finite index set may enumerate anchor orders. This discharges the previous prime-by-prime identities under that single geometric hypothesis.

**Remaining.** Efficient conversion for arbitrary residual forests with a bound in the feedback set size alone, including local counting. End-to-end executable interval graph construction and enumeration, decoding, arithmetic bit costs and FPT time. Construction of rooted expressions from the residual Hasse forest and proof of conditional volumes and the summed real identity for actual posets. Efficient forest evaluation, Boolean compilation, circuit size and unconditional recovery. Hardness still needs FPT bit-time proofs for building queries, prime search, decoding and CRT. The headline remains open.

**Reproduction.** From a git archive of the snapshot, use the tranche 11 objects for unchanged prerequisites and Treedepth. Rebuild the following nine modules in table order with the shared lock, trust zero and warnings as errors, then run the audit and `leanchecker -v MathProofs.HasseStarForest.<module>` on each. All passed. The 275 named checks and full declaration sweep used only `propext`, `Classical.choice` and `Quot.sound`. The changed Lean scan against master and whitespace check were clean.

| Scope | Declarations | Theorems |
|---|---:|---:|
| AnchorSkeleton | 25 | 17 |
| ChainCode | 22 | 15 |
| IntervalSchedule | 54 | 40 |
| IntervalGraph | 16 | 11 |
| IntervalCRT | 18 | 5 |
| ScanRecovery | 32 | 8 |
| RatioRecovery | 17 | 9 |
| ForestField | 30 | 18 |
| ForestMoment | 23 | 17 |
| All 66 modules | 2283 | 1656 |

Two offline builds produced identical 14-page PDFs accepted by Ghostscript. SHA-256 is `99730517e2a76255cf9a7a1952841ec6645daf0981164f890267960221b475a2` for the PDF and `b648e4f6addb1602c85124192813cc5e8219f634cd2b381134ca8571432280a0` for the TeX.

## Tranche 11 update, 22 December 2026

**PARTIAL** at Lean snapshot `94d264e292`. This update supersedes the earlier totals.

* `BlockShuffle.count` applies to a base order with a supplied Hasse vertex cover of size $K$ and a partition uniform for strict comparisons. Add arbitrary within-block constraints. Rearranging each block in its occupied positions proves that the new count times the product of block factorials equals the base count times the product of local counts. The base uses at most $K!$ interval queries with $K+1$ anchors each, independently of the number of blocks. Unlike gap enumeration, this can handle arbitrarily many disjoint pairs with identical external comparisons by dividing by two per pair. The theorem assumes the base, partition and uniformity. It does not supply local counts.
* `FactorEnumeration` enumerates copied tuples and filters their Cartesian products with a bounded overlap test. `edges_eq` identifies the result with the factor graph. `candidate_pairs` bounds the number of tests for all ordered colour pairs by $[r(n+1)^3(p-1)]^2$. The domains, scopes and weights are supplied. The interval graph still uses a noncomputable factor numbering.
* `ScanLift` implements list CRT at the scanned primes, proves agreement with the finite-set lift and bounds the result by $2^{k\,\mathrm{size}(M)}$ strictly. `ScanRecovery` uses this lift in both `recover_scan` and `clique_scan`. For the latter, with $M_*=64(S^{56}+k+1)^2$, the scan makes at most $(M_*+1)^2$ visits and each query has fewer than $(k^2+2)M_*$ labels. The charge is for one scan. It does not assert sharing between calls or count arithmetic and list indexing.
* `ForestPieces` expands products, both directions of child messages and full root integrals over supplied allowed pieces. Each term has degree at most the expression size $s$ in vertices, sign of magnitude one and at most $s$ divisors in $[1,s]$. `ForestField` proves products of roots have zero free power. The term coefficients reduce for $p>s$. The endpoint polynomial has total degree at most $s$, so `forest_tickets` identifies its field moment with a count modulo $p$ for $K+s\le n<p$. The expansion can grow exponentially.
* `RatioRecovery` encodes weighted ratio-grid witnesses injectively with exactly $K+1$ bits set among $(K+1)(n+p)$ positions. `recover_tickets` recovers any count at most $N!$ given the factorial-scaled field identities at the selected primes. No circuit or unconditional forest identity is assumed proved.

**Remaining.** Efficient feedback-only conversion for arbitrary residual forests. End-to-end reverse graph construction from intervals including enumeration and coding, decoding, bit costs and FPT time. Construction of rooted expressions from the residual Hasse forest, proof of their conditional volume semantics and reduction of the real moment to the field formula across anchor orders, efficient evaluation, Boolean compilation, circuit size and unconditional recovery. Hardness still needs FPT time for query construction, prime search including bit costs, decoding and CRT. The headline remains open.

**Reproduction.** Append the seven modules in table order to tranche 10. From a git archive of the Lean snapshot, use the previous 56 objects and Treedepth prerequisite, the shared build lock, trust zero and warnings as errors. Run the audit and replay each new module with `leanchecker -v MathProofs.HasseStarForest.<module>`. All seven passed. The audit checked 265 named statements and swept every project declaration. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The scoped scan and whitespace check were clean.

| Scope | Declarations | Theorems |
|---|---:|---:|
| BlockShuffle | 20 | 13 |
| FactorEnumeration | 20 | 16 |
| ScanLift | 4 | 3 |
| ScanRecovery | 32 | 8 |
| RatioRecovery | 17 | 9 |
| ForestPieces | 111 | 50 |
| ForestField | 30 | 18 |
| All 63 modules | 2207 | 1604 |

Two offline builds produced identical 13-page PDFs accepted by Ghostscript. SHA-256 is `ed4a7636cfe171188a55e19c676e36eee3d8b3aa51036eff0abe65c3d231f3e7` for the PDF and `b19da24c902021c1ab550a35c0712fcd1d6f74365d98efc178544c9775e9cac8` for the TeX.

## Tranche 10 update, 22 December 2026

**PARTIAL** at Lean snapshot `7c8a2547fc`. This section supersedes earlier scope and totals.

* [BucketOrder](lean/MathProofs/HasseStarForest/BucketOrder.lean) proves that for any relation increasing weakly across ordered blocks, labellings respecting both the relation and the strict block order are in bijection with independent local extensions. Restriction compresses ranks. Ordering by block and local rank recovers the global order.
* [GapPartition](lean/MathProofs/HasseStarForest/GapPartition.lean) assigns each label the sum of the numbers of anchors strictly and weakly before it. `profile_eq` characterizes equality of profiles by strict block order. `count` sums products over distinct realizable profiles weakly increasing along the relation. Realizability uses arbitrary labellings.
* [GapOracle](lean/MathProofs/HasseStarForest/GapOracle.lean) proves `weighted` for every finite poset and supplied anchors. In the order comparing all distinct blocks every cover touches an anchor. The interval queries of `WindowOracle` therefore have $K+1$ anchors and $n+1$ labels. Their sum for profile $b$ is exactly the product of block factorials. Multiply by the product of counts respecting internal residual covers and divide by the product of factorials. Summing gives the original count. The oracle factor cancels, the internal counts can include the original problem at $K=0$, and even one isolated anchor with $n$ isolated outside labels gives $2^n$ profiles. An efficient feedback-only reduction remains open.
* [TrialSearch](lean/MathProofs/HasseStarForest/TrialSearch.lean) implements a scan through $M=64(b+k+1)^2$ using trial division. `search_spec` bounds visits to candidate and divisor list cells by $(M+1)^2$. `selected_spec` supplies a computable family of $k$ distinct primes above $b$ within this window. The visit count excludes list construction, indexing and arithmetic bit costs. The previous recovery statements still use their original prime choices.

**Remaining.** Besides the feedback-only reduction, the reverse graph still needs efficient enumeration, integration of prime selection, decoding and bit costs, and an end-to-end FPT running time. The general forest argument needs the recurrence, degree and coefficient bounds, connection to the field identity, Boolean compilation, circuit size and recovery. Hardness still requires FPT time for query construction, prime search and CRT.

**Reproduction.** Append the four modules below in order to tranche 9. The changed scope was compiled from a git archive against the 52 previous objects and the Treedepth prerequisite under the shared lock with trust zero and warnings as errors. Run the audit and replay each added module using `leanchecker -v MathProofs.HasseStarForest.<module>`. The audit checked 243 named statements and swept every declaration in all 56 modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The scoped proof scan and whitespace check were clean.

| Scope | Declarations | Theorems |
|---|---:|---:|
| BucketOrder | 16 | 9 |
| GapPartition | 26 | 18 |
| GapOracle | 15 | 10 |
| TrialSearch | 35 | 21 |
| All 56 modules | 1973 | 1487 |

Two offline builds produced identical 12-page PDFs accepted by Ghostscript. SHA-256 is `18870f25fc4d06b420d8c77520981be71472502c191607b0af779e13addf392d` for the PDF and `e6f8cd14d6e18646766f9366d7effec285c7ac1b35a39177733ed8745b0da43d` for the TeX.

## Tranche 9 update, 22 December 2026

**PARTIAL** at Lean snapshot `801554eae1`. This section supersedes the scope and totals in the historical reports below.

* [IntervalGraph](lean/MathProofs/HasseStarForest/IntervalGraph.lean) proves `graph_residue` with $5K^2+3K+1$ colours. Give a slot its signed coefficient inside the legal range and zero outside. Assign a reciprocal at every block end. Illegal inputs vanish before eliminating registers, including inputs that would overflow. Legal inputs admit a unique trace, and mapping their finite coordinates to natural numbers gives a bijection onto the table domain. The multicoloured clique count reduces to the table sum.
* [PrimeWindow](lean/MathProofs/HasseStarForest/PrimeWindow.lean) derives $m\le\pi((8m)^2)$ for $m\ge1$ from Mathlib's bounds on Chebyshev's $\psi$. Removing the integers through $b$ gives $k$ distinct primes in $(b,64(b+k+1)^2]$.
* [IntervalCRT](lean/MathProofs/HasseStarForest/IntervalCRT.lean) proves `recover` for positive forward items with arbitrary finite padding and an enumeration of the node type. With $N$ nodes and register bound $n=K+\sum D+\sum d$, take $N+1$ primes above $n+N+1$ in the preceding window. Their product exceeds $N!$. At each prime multiply the graph answer by $N!$ and divide by $\prod d$ in the field. The Chinese remainder lift equals the exact extension count, including the empty case.
* [QueryDepth](lean/MathProofs/HasseStarForest/QueryDepth.lean) proves `TreedepthLE` at $K+2$ for Hasse adjacency of the transitive closure of the generators. [QueryBags](lean/MathProofs/HasseStarForest/QueryBags.lean) proves the width $K+1$ certificate in a rooted-forest formulation. Bags of ancestors including the vertex cover vertices and edges. Each occurrence connects to the vertex's own bag by a path inside its occurrences. Roots can be joined to an empty bag. No minimization over decompositions is required.
* [RatioGrid](lean/MathProofs/HasseStarForest/RatioGrid.lean) proves `ratio_grid` for a supplied polynomial over the prime field with $K+\sum_i a_i\le n<p$ on every support exponent. Substitution of suffix products and the Jacobian factor turn each exponent into $t+\sum_{i\le t}a_i<n$. Tensor quadrature gives the ordered moment by evaluation, even at coincident or zero coordinates.

**Remaining.** The cover enlargement still cannot give a feedback-only bound on arbitrary residual forests. Disjoint edges already require an unbounded cover at feedback number zero. A different conversion remains open. For promised membership, graph enumeration, prime search and decoding costs including bit operations and the end-to-end FPT runtime remain. The general #W[P] argument needs the forest recurrence and its degree and coefficient bounds, connection to the field formula, Boolean compilation and circuit size, and recovery. Hardness still needs FPT running time for constructing queries, searching primes and lifting answers.

**Reproduction.** Append the six modules in table order to tranche 8, compiling the unchanged prerequisite `MathProofs.HasseTreedepth.Treedepth` before QueryDepth. Build from a git archive with the previous 46 objects as prerequisites, the shared lock, trust zero and warnings as errors. Run the audit and replay each new module with `leanchecker -v MathProofs.HasseStarForest.<module>`. The audit checks 233 named statements and sweeps all declarations in the 52 HasseStarForest modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The scoped proof scan was empty.

| Scope | Declarations | Theorems |
|---|---:|---:|
| IntervalGraph | 15 | 10 |
| PrimeWindow | 4 | 4 |
| IntervalCRT | 18 | 5 |
| QueryDepth | 41 | 29 |
| QueryBags | 9 | 7 |
| RatioGrid | 8 | 7 |
| All 52 modules | 1881 | 1429 |

Two offline builds gave identical 11-page PDFs. SHA-256 is `72ece0cf3bc379059cf8831f5f8beae08eaad6b90e73a669be91c8eb183c6903` for the PDF and `313b87a0e0944aecf141e25aa181ac856bc591abe329f7075d63a8c9262bfaed` for the TeX.

## Tranche 8 update, 22 December 2026

**PARTIAL** at Lean snapshot `62286f7957`. This update supersedes the earlier scope and reproduction counts.

* [ResidualMatching](lean/MathProofs/HasseStarForest/ResidualMatching.lean) proves `matching_cover` and `matching_oracles`. If every matching of residual covers has size at most $b$, adding the endpoints of a maximum matching gives a Hasse vertex cover of size at most $K+2b$. Thus at most $(K+2b)!$ branches suffice, each using at most $K+2b+1$ query anchors. This works without acyclicity. Even a disjoint union of edges can have arbitrarily large $b$ at $K=0$, so the argument does not bound the parameter for general feedback sets.
* [IntervalResidue](lean/MathProofs/HasseStarForest/IntervalResidue.lean) proves the slot masses sum to the item mass. Every legal choice contributes at most that mass across the exponents before padding. Each denominator is therefore at most $K+\sum D+\sum d$. For a prime above this bound, `moment_residue` reduces the grouped moment using the integer coefficient rows.
* [IntervalRecovery](lean/MathProofs/HasseStarForest/IntervalRecovery.lean) proves `count_moment` and `count_residue` for positive forward items and arbitrary finite padding families with a finite enumeration of the node type. Multiply the table sum by the factorial of the node count and divide by the product of the item sizes in the field. This gives the extension count modulo the prime. No special padding or conserving-subset filter is needed.
* [ChainFactors](lean/MathProofs/HasseStarForest/ChainFactors.lean) constructs unary and ternary factors covering the slots and registers. The first unary register test enforces zero. For $s$ slots, $m$ additions and common domain $[0,n]$, there are at most $(s+2m+1)(n+1)^3(p-1)$ copied vertices. Given a valid trace for every input, `evaluate` eliminates all registers from the modular count by uniqueness. [FactorGraph](lean/MathProofs/HasseStarForest/FactorGraph.lean) constructs a `PartiteGraph` for any enumeration of the factors and proves its multicolored clique count equals the compatible-choice count.
* [IntervalSchedule](lean/MathProofs/HasseStarForest/IntervalSchedule.lean) uses one running sum with $K$ blocks of $2K+1$ additions. At $t$ read the $K+1$ outgoing slots and the $K$ incoming slots. Charge $1+D_t$ with the outgoing cap. The $K(K+1)$ slot variables, registers and updates give $5K^2+3K+1$ factors. For every legal input and sufficient register bound, `registers` proves unique existence and `register_value` identifies each block endpoint with its moment denominator.

**Remaining.** A bound in the feedback set size alone for arbitrary residual forests is open. For promised membership, reconcile legal slot inputs with the common-domain sum (including zero contributions for illegal choices), put the row coefficients and inverse denominators on the unary factors, and prove that the resulting graph count gives the table sum. The separate residue formula then applies. Prime selection and CRT recovery for this reverse reduction, enumeration and bit costs remain. General #W[P] still needs the forest recurrence, ratio substitution, degree bounds, Boolean compilation, circuit size and recovery. Hardness still needs the FPT running time and treedepth and treewidth proofs.

**Reproduction.** Append the six modules below in order after tranche 7. From an archive of `5abb9fade5` the first five were compiled against the previous 40 objects, audited and replayed. From `62286f7957` the sixth was compiled against those 45 objects, audited and replayed. Both builds used the shared lock, trust zero and warnings as errors. Run `leanchecker -v MathProofs.HasseStarForest.<module>` for each new object. The final audit checks 221 named statements and sweeps every declaration. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The scoped proof scan was empty.

| Scope | Declarations | Theorems |
|---|---:|---:|
| ResidualMatching | 9 | 6 |
| IntervalResidue | 9 | 6 |
| IntervalRecovery | 11 | 3 |
| ChainFactors | 31 | 21 |
| FactorGraph | 10 | 6 |
| IntervalSchedule | 49 | 38 |
| All 46 modules | 1786 | 1367 |

Two offline builds gave identical 11-page PDFs. SHA-256 is `a086df40465a0254a393769c6f2d2489ce2c2776b7aabaaf78d48ef6eb9ee4df` for the PDF and `7aaf2fe7c1fa21d79f945c1851500cc01a7c3fa56f5c1a0b32f03d8e2f9c0e8c` for the TeX.

## Tranche 7 update, 22 December 2026

**PARTIAL** at Lean snapshot `aec1feece7`. [WindowOracle](lean/MathProofs/HasseStarForest/WindowOracle.lean) proves a bounded conversion for a supplied **Hasse vertex cover**. For $K$ supplied anchors on $n$ labels, `count_oracles` sums over the $K!$ orders. Each accepted order contributes the extension count of the reflexive-transitive closure of `IntervalStarHasse.Generator` with $K+1$ anchors, $n+1$ labels, unit items and no padding. Rejected orders contribute zero.

* Insert a new anchor at index zero and shift the chosen order up one. Each nonanchor becomes a root. Use its last lower anchor as source, defaulting to zero, and its first upper anchor as destination, defaulting to the cap. This handles a label with neither neighbour as well as one-sided windows.
* Check the windows on the anchors themselves and require all items to point forward. By `valid_of_windows` a failed check precludes any extension. By `respects` the lifted labelling respects the oracle precisely as required for an accepted order.
* The new anchor precedes all other labels, including every root through its source. Thus its position is forced. Deleting it and shifting back inverts the lift, without a multiplicity factor (`bottom`, `lift_range`, `lift_inj`, `count_branch`).

[BoundedChain](lean/MathProofs/HasseStarForest/BoundedChain.lean) proves that one initialization and $m$ ternary additions with nonnegative unary costs have a unique witness in $[0,n]$ exactly when the final sum is at most $n$. This handles an empty chain too. [FactorResidues](lean/MathProofs/HasseStarForest/FactorResidues.lean) takes a supplied covering factor system over a nonzero modulus $p$. The count of compatible local choices with least-residue multiplicities reduces to the sum of products of weights. For $r$ factors of arity at most three and domains of size at most $n+1$, the total number of copied vertices is at most $r(n+1)^3(p-1)$.

For a feedback set the tranche 6 enlargement still depends on $n$. The proof does not encode general residual forests or even arbitrary residual stars with a parameter bound in the original $K$. Promised membership still needs assembly of the bounded chains into a covering system with $O(K^2)$ factors, proof of the interval-specific bounds, passage to a graph and modular recovery of the extension count, prime and CRT complexity, enumeration and bit costs. General #W[P] still needs the forest recurrence, ratio substitution, degree bounds, Boolean compilation, circuit size and recovery. Hardness still needs FPT running time and the treedepth and treewidth proofs.

Append `WindowOracle`, `FactorResidues` and `BoundedChain` after `AnchorPartition` for reproduction. The changed modules were built from an archive with the previous 37 objects as prerequisites under the shared lock with trust zero and warnings as errors. The audit checks 201 named statements and all declarations. Replay with `leanchecker -v MathProofs.HasseStarForest.WindowOracle` and similarly for the other two modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

| Scope | Declarations | Theorems |
|---|---:|---:|
| WindowOracle | 45 | 29 |
| FactorResidues | 6 | 4 |
| BoundedChain | 6 | 4 |
| All 40 modules | 1667 | 1287 |

Two offline builds produced identical ten-page PDFs. SHA-256 is `90f3e075b9c8aa14b15995238808eb59a738214ece5a7ecbbe865c5ca5c0f33e` for the PDF and `ab1634151a4c4093326b99127e2c4fb7f8e37550f9744745560ff584e3d45904` for the TeX.

## Tranche 6 update, 22 December 2026

**PARTIAL** at Lean snapshot `c0a1da804c`. [AnchorPartition](lean/MathProofs/HasseStarForest/AnchorPartition.lean) splits the extension count of any finite relation over all orders of any embedded set of anchors. The equivalence `split` compresses the anchor positions of a labelling to consecutive ranks. By `compress_eq` exactly one order accepts each extension. The inverse forgets the ranks. The sum in `count_split` includes incompatible orders with count zero.

For a finite poset, `branch_iff` replaces all comparisons touching the anchors by interval constraints. In a fixed anchor order each label must follow its last lower cover among the anchors and precede its first upper cover there, whenever these exist. The constraints also apply to anchors, rejecting inconsistent orders. The other tests are precisely the original covers with neither endpoint anchored. The proof uses generation of a finite order by covers. In particular, it does not recompute covers after deletion.

* `count_windows` removes all remaining edge tests when the anchors cover the Hasse graph.
* `feedback_windows` takes a supplied set of $K$ anchors on $n$ labels with acyclic remaining Hasse graph (deleted vertices retained as isolates). A two-colouring gives a vertex cover by adjoining the smaller colour class outside the anchors. The count equals a sum over the orders of this enlarged set of at most $K+\lfloor(n-K)/2\rfloor$ anchors, with only the chain and endpoint tests in each summand. This includes empty sets and isolated labels.

The new bound depends on $n$ even for $K=0$. The sum may have factorially many branches. A window can lack either or both endpoints. There is no translation here to the specific `IntervalStarHasse.Generator` oracle with bounded parameter. For the general #W[P] argument this closes the order partition. The forest recurrence, ratio substitution, degree bounds, Boolean compilation, circuit size and recovery remain open. The promised interval reduction still needs bounded ternary relations with unique auxiliaries and size bounds, modular clique decoding, prime and CRT complexity, enumeration and bit costs. The hardness reduction still needs FPT running time and the treedepth and treewidth proofs.

Append `AnchorPartition` after the tranche 5 list. The changed-scope build used an archive of the snapshot with the 36 previous objects as prerequisites, the shared lock, trust zero and warnings as errors. The updated audit checks 192 named statements and all declarations. Replay with `leanchecker -v MathProofs.HasseStarForest.AnchorPartition`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

| Scope | Declarations | Theorems |
|---|---:|---:|
| AnchorPartition | 33 | 22 |
| All 37 modules | 1610 | 1250 |

Two offline builds produced identical nine-page PDFs. SHA-256 is `fe0dbd5b89f4d19bb5bdb4e5638d9539f13fb7c4dfd3f29e3e0675e5e0f2b1c2` for the PDF and `cca77f6dae3ceb8181804673b6145a78a88fd0ddef33ed81f1001cf1a509c974` for the TeX. Earlier updates below describe their respective snapshots.

## Tranche 5 update, 22 December 2026

**PARTIAL** at Lean snapshot `0577766917`. [CoefficientTable](lean/MathProofs/HasseStarForest/CoefficientTable.lean) computes all signed coefficients of a supplied interval block in one integer vector. Start with the unit vector at degree zero. Each size $w$ updates every entry by $c'(h)=c(h)-c(h-w)$, with negative indices read as zero. The vector can be truncated to any length since the update never reads a larger index.

* `signedCoeff_insert` splits the powerset into subsets omitting and containing the new item. `table_spec` proves agreement after casting to rationals for every duplicate-free list of item **identities**. Sizes may repeat or vanish.
* `table_bound` gives magnitude at most $2^j$ for a row built from $j$ items. For $r$ items of mass $M$, `writes` gives $(r+1)(M+1)$ charged cell writes at width $M+1$, including initialization. The cost model charges one write per output entry of each vector. It does not model machine time, memory allocation or bit-operation costs.
* `tableMoment` substitutes those rows into `groupedMoment` for arbitrary padding. Its proof shows every lookup is in bounds. The table builder is executable given a list of sizes. Slot enumeration and the rational moment remain mathematical definitions, and the sum over all slot choices can still be large.

The input still supplies the intervals. No count-preserving conversion from general feedback sets is proved. Promised membership still needs the bounded ternary relations with unique auxiliaries and size bounds, modular clique decoding, prime selection and CRT complexity, and an end-to-end running-time proof. The general #W[P] argument still needs the anchor partition, forest recurrence, ratio substitution, degree bounds, Boolean compilation, circuit size and reconstruction. The hardness reduction's FPT running time and the treedepth and treewidth arguments remain open in Lean.

For reproduction append `IntervalGrouping`, `GridWitness`, then `CoefficientTable` under `MathProofs.HasseStarForest` to the historical 33-module list below. The changed-scope run used an archive of the Lean snapshot, the 35 prior objects as prerequisites, the shared lock, trust zero and warnings as errors. Run the updated audit and `leanchecker -v MathProofs.HasseStarForest.CoefficientTable` on the new object. The audit checked 187 named statements and swept all declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

| Scope | Declarations | Theorems |
|---|---:|---:|
| CoefficientTable | 33 | 25 |
| All 36 modules | 1577 | 1228 |

Two offline builds produced identical nine-page PDFs accepted by Ghostscript. SHA-256 is `351473ba9d6f01bdd7ac29a0c1b204bc9eab1bf6068497e615ecced15b40f560` for the PDF and `d128ac4dc93b3bbfffc614a0dc3128481c2a2920bef2d2295bcd3f0eb50004a0` for the TeX. Earlier snapshots below retain their historical counts and hashes.

## Tranche 4 update, 22 December 2026

**PARTIAL** at Lean snapshot `ddafafcbb3`. The earlier four verification passes below are historical. Their counts, hashes and 33-module reproduction apply to `cf0bea1932`.

* [IntervalGrouping](lean/MathProofs/HasseStarForest/IntervalGrouping.lean) proves `groupedMoment` for arbitrary padding. There are $K(K+1)$ slots, including empty endpoint pairs. In each slot of mass $M$, group the binomial expansion by selected mass $h$ between zero and $M$. The signed subset sum gives the coefficient. The two exponents are $h$ and $M-h$, with the cap contributing no variable. Multiplication followed by the ordered moment gives exactly the grouped rational sum. This argument assumes the interval description. It does not construct it from a feedback set.
* [GridWitness](lean/MathProofs/HasseStarForest/GridWitness.lean) proves `witness_count` for any cube polynomial satisfying the individual degree bounds and $n<p$ with $p$ prime. The fibre above a grid point has cardinality the least residue of the weighted evaluation. The map to sets of block-label pairs is injective (`bits_injective`) and each image has cardinality $K+1$ (`hamming`).

The [promised membership note](research/reports/2026-11-29-hasse-star-forest-hardness/INTERVAL-STAR-MEMBERSHIP.md) supplies a reverse Turing reduction for interval inputs. The [forest note](research/reports/2026-11-29-hasse-star-forest-hardness/HASSE-FOREST-UPPER.md) uses a different target for general feedback sets. Neither supplies a count-preserving conversion of arbitrary feedback-set inputs to interval stars. That requested conversion remains open here. For promised membership the efficient coefficient computation, bounded ternary factor construction, modular clique decoding and full prime/CRT complexity argument remain. For the general upper bound the anchor partition, forest recurrence, ratio substitution and degree proof, circuit construction and size, and end-to-end recovery remain. Earlier running-time and graph-parameter gaps remain unchanged.

The changed modules were built from an archive of the snapshot with the 33 prior modules as prerequisites, using the trust-zero flags below and the shared lock. The audit now imports both modules and checks 182 named statements and all declarations. Replay the changed modules individually with `leanchecker -v MathProofs.HasseStarForest.IntervalGrouping` and `leanchecker -v MathProofs.HasseStarForest.GridWitness`. To reproduce from scratch append those two module names to the list below before running the updated audit.

| Scope | Declarations | Theorems |
|---|---:|---:|
| IntervalGrouping | 16 | 9 |
| GridWitness | 9 | 4 |
| All 35 modules | 1544 | 1203 |

Only `propext`, `Classical.choice` and `Quot.sound` appear in the axiom sweep. Two offline builds gave the same nine-page PDF. SHA-256 for the current paper is `bf5ec29723d9d0c3ea5d72c977e292beb7e62c519785cacce1ffe43d664381f1` (PDF) and `1dbccaaa920ab5ca3f945f5038ddde34fa8d2fda444be1cf017e0e44d81d3b39` (TeX).

## What the kernel checked in the first four passes
An item is an element of a finite type `E` with a start anchor `src e : Fin K`, an optional end anchor `dst e : Option (Fin K)` (`none` is the virtual cap $1$) and a size `d e : ℕ`. `Cut.Forward src dst` says every item points to a later anchor or to the cap. `Cut.cutLoad src dst d S t` is the total size of the items of `S` that cross the cut behind anchor $t-1$. The oracle poset is `IntervalStarOracleSize.Oracle p T dst d`: $K$ anchors in a chain, one root per item with `d e - 1` private predecessors, and `pad p T (beta dst d) t` padding labels below anchor $t$.

```lean
-- A. OrderedIntegral.orderedMoment (ItemPolynomial.oraclePoly ℚ src dst d D)
--      = SignedFilter.signedSum src dst d T p
ItemPolynomial.orderedMoment_oraclePoly (src dst d T p D)
    (hD : ∀ i, (D i : ℤ) = pad (p : ℤ) T (beta dst d) i.val) (hfwd : Cut.Forward src dst)

-- B. Reduces p (K! * p ^ K * signedSum src dst d T p) (signedCount src dst d T)
SignedFilter.signedSum_reduces (src dst d T) [Fact p.Prime]
    (hpT : 0 ≤ T) (hKp : K < p) (hp : T + 1 + ∑ e, ((d e : ℕ) : ℤ) < (p : ℤ))

-- C. card (Oracle p T dst d) = K * p - T + sinkMass dst d;  padicValNat p n! = K;
--    ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0
IntervalStarOracleSize.exactOracleCard, .factorialValue, .factorialUnit

-- D. ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
--      Reduces p (K! * (n! : ℚ) * orderedMoment (oraclePoly ℚ src dst d (dummy labels)))
--        ((u : ZMod p) * signedCount src dst d T)
OracleResidue.normalizedMoment_reduces (src dst d T p) [Fact p.Prime]
    (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K) (hp) (hd : ∀ e, 0 < d e) (hfwd)
    (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T + (p : ℤ))

-- F. (volume (orderPolytope (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d)))).toReal
--      = ((oracleVolume src dst d T p : ℚ) : ℝ),
--    where oracleVolume = oracleMoment / sizeProduct,  sizeProduct d := ∏ e, (d e : ℚ)
OracleResidue.volume_oraclePolytope (src dst d T p) (hd : ∀ e, 0 < d e) (hfwd)
OracleResidue.volumeIdentity (src dst d T p) (hd : ∀ e, 0 < d e)
    : VolumeIdentity src dst d T p (oracleVolume src dst d T p)
--    VolumeIdentity src dst d T p V  :=  V * sizeProduct d = oracleMoment src dst d T p

-- S. For every finite poset (Stanley's identity):
--    (volume (orderPolytope X (· ≤ ·))).toReal = Nat.card (LinearExtensions X (· ≤ ·)) / (card X)!
StanleyIdentity.volume_orderPolytope_eq (X) [PartialOrder X]
StanleyIdentity.oracle_stanleyIdentity (src dst d T p) (hd : ∀ e, 0 < d e) (hfwd)
    : StanleyIdentity src dst d T p (oracleVolume src dst d T p)

-- E, unconditional.
--    StanleyIdentity src dst d T p V  :=  (extensionCount src dst d T p : ℚ) = (n! : ℚ) * V
StanleyIdentity.oracleResidue (src dst d T p) [Fact p.Prime] …
    : ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      Reduces p (K! * (sizeProduct d : ℚ) * ((extensionCount src dst d T p : ℕ) : ℚ))
        ((u : ZMod p) * signedCount src dst d T)
StanleyIdentity.oracleResidue_zmod (src dst d T p) [Fact p.Prime] …
    : ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      ((extensionCount src dst d T p : ℕ) : ZMod p) = ((K! * (∏ e, d e : ℕ) : ZMod p))⁻¹ * u * signedCount

-- G, H, I, third pass.  For a network net : CliqueNetwork.Network k G of a k-partite graph G,
--      with K = 1 + 2m + k, T = W(H + 2m) + U, items of size W * tag + payload (the record).
-- G. Conserves net S ↔ ∃ (v : ∀ i, G.V i) (hv : IsMClique G v), subsetOf net v hv = S
CliqueNetwork.conserves_iff (net) {S}
CliqueNetwork.card_conserves (net) {S} (h : Conserves net S) : S.card = 4 * net.m + k + 1

-- H. signedCount net.src net.dst net.d net.T = (-1) ^ (4m + k + 1) * mcliqueCount G
CliqueNetwork.signedCount_eq (net)

-- I. ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
--      extensionCount ≡ (K! * (∏ e, net.d e : ℕ))⁻¹ * u * ((-1) ^ (4m + k + 1) * mcliqueCount G)   (ZMod p)
CliqueNetwork.extensionCount_residue_zmod (net) [Fact p.Prime] (hU : 1 ≤ net.U) (hKp : K < p)
    (hp : T + 1 + ∑ e, ((d e : ℕ) : ℤ) < (p : ℤ))

-- J. mcliqueCount (ofSimpleGraph H k) = k ! * kcliqueCount H k
PartiteClique.mcliqueCount_ofSimpleGraph (H : SimpleGraph V) (k)

-- K. ∃ p : Fin k → ℕ, primes, injective, primeBound net < p i ≤ 2 ^ k * S ^ 56,
--      1 + 2 * net.m + k = k ^ 2 + 1, oracleSize net (p i) < 2 ^ k * S ^ 59,
--      k ! * kcliqueCount H k = crtLift p (fun i => decoder net (p i) (extensionCount … (p i)))
--    with net = mkNetwork (ofSimpleGraph H k) hk and S = scale k (Fintype.card V)
CliqueNetwork.cliqueCount_reduction (H : SimpleGraph V) (hk : 2 ≤ k)
```

Abbreviated as Lean, with implicit arguments dropped. The statements of Theorems A, D, S, F and E are spelled out as Lean in the paper, in the preprint README and in the proof map, those of H and I in the paper and the README; the audit type-checks the printed statements of S, F and E verbatim, those of G, H and I with the namespaces `PartiteClique` and `CliqueNetwork` opened, and that of K verbatim; the README's blocks compile as printed.
* **Items, anchors, cuts.** `Cut.dstNode` maps an item's end to the anchor it enters or to a virtual node $K+1$. `Cut.Forward` requires `src e < dstNode e`. `Cut.exact_load_iff` (needs `0 < K`): load `T` on each of the $K$ cuts iff `outflow src d S 0 = T` and `outflow src d S t = inflow dst d S t` for every internal node `t`. The subsets counted by B are therefore the conserving selections of the record.
* **The oracle polynomial.** `ItemPolynomial.oraclePoly R src dst d D = padPoly R D * ∏ e, itemPoly R src dst d e`, where `itemPoly … e = capPoly R dst d e - X (src e) ^ d e` and `capPoly` is `1` or `X j ^ d e`. It is defined over any commutative ring; `ItemPolynomial.capOf dst x e` is the end of item `e` under a valuation `x` of the anchors, `ItemPolynomial.eval_oraclePoly` evaluates the polynomial at `x`, and `ItemPolynomial.oraclePoly_map` commutes with ring homomorphisms. The moment is taken over `ℚ`.
* **The ordered moment.** For `a : Fin K → ℕ` the monomial `∏ t, X t ^ a t` has moment `monoDen a = ∏ t, (t + 1 + prefixSum a t)⁻¹`, with `prefixSum a t = ∑ i ∈ Iic t, a i`. `orderedMoment` sums `coeff a * monoDen a` over the support. It is linear (`orderedMoment_add`, `_sum`, `_const_mul`). `iterIntegral K f y` is the iterated Bochner integral of `f` over $\{0<x_0<\cdots<x_{K-1}<y\}$, first coordinate innermost (`iterIntegral_zero`, `iterIntegral_succ`). `iterIntegral_eval` evaluates it on every real polynomial, `iterIntegral_eval_cast` identifies the real value of `orderedMoment f` with the integral of `f` mapped into `ℝ`, and `iterIntegral_one` gives the simplex volume `1/K!`.
* **The expansion.** `prod_sub_expand` expands a product of differences over the powerset in any commutative ring; `prod_pieces` identifies the `S`-term with the monomial of exponent `termExp S`, the sizes of the items of `S` at their start anchors and of the other items at their end anchors; `oraclePoly_expand` is the expansion of the oracle polynomial with the sign as a constant coefficient.
* **Prefix exponents.** `sum_indExp`: through anchor `t`, a forward item contributes its size once, at its end anchor if that is at most `t`, and once more if it is selected and crosses the cut behind `t`. `prefixSum_termExp`: the prefix of `termExp S` through `t` is `beta dst d t + cutLoad src dst d S (t+1)`. `cast_prefix_padded`: with `D` the padding of the record the prefix is `(t+1) * p + (cutLoad … - T)`, from `IntervalStarConstruction.prefix_pad` and `sum_Iic_eq_sum_range`.
* **The filter.** `IntervalPrimeFilter.Reduces p q z` is `∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ q = a / b ∧ z = a / b`. It is unique (`reducesUnique`), and closed under sums and products of integers and reducible rationals. `normalizedFilter`, `normalizedProduct`, `normalizedRange`, `normalizedWeightedRange` are the termwise filter. `SignedFilter.signedSum_reduces` applies it to the actual cut loads; every load error has magnitude below `p`.
* **The oracle size.** `exactOracleCard` needs `0 < K`, positive sizes and a nonnegative padding; `pad_nonneg_of_prime_bound` and `dummyLeaves_pad` provide the latter from `T + 1 + ∑ d < p`; `oracleCard_band` gives `K * p ≤ n < (K + 1) * p` from `T ≤ sinkMass < T + p`.
* **The order and the extensions.** `OracleResidue.oracleLe` is the reflexive-transitive closure of `IntervalStarHasse.Generator`; `oracleLe_partialOrder` proves it antisymmetric for forward items, using the strict rank increase along generators. `LinearExtensions X r` is `{f : X ≃ Fin (Fintype.card X) // ∀ a b, r a b → f a ≤ f b}` and `extensionCount` its cardinal.
* **The order polytope.** `OrderPolytope.orderPolytope X r` is the set of `x : X → ℝ` with `x v ∈ Icc 0 1` for every label and `x u ≤ x v` whenever `r u v`. It depends only on the reflexive-transitive closure (`orderPolytope_reflTransGen`), is closed (`isClosed_orderPolytope`) and compact (`isCompact_orderPolytope`), its indicator is integrable, and its volume is the integral of that indicator (`volume_orderPolytope`, through `FiberedIntegral.integral_indicator_one` and `volume_eq_ofReal_integral_indicator`).
* **The volume, by Fubini's theorem.** `OraclePolytope.oracleSplit` reads a valuation of the nodes by kind of node — anchors with roots, then private predecessors, then padding labels — and preserves Lebesgue measure (`measurePreserving_oracleSplit`, through `MeasurableEquiv.piCongrLeft`, `sumPiEquivProdPi`, `prodAssoc` and Mathlib's volume-preserving lemmas for them). `OraclePolytope.oracleRegion` is a fibered product of intervals: anchors in the ordered simplex, each root in `Icc (x (src e)) (capOf dst x e)`, each private predecessor in `Icc 0` and its root, each padding label in `Icc 0` and its anchor. `OraclePolytope.anchor_chain` puts the anchors in a chain in the oracle order, and `OraclePolytope.mem_orderPolytope_iff` says a valuation respects the oracle order exactly when its split lies in the oracle region; hence `oracleSplit` maps the order polytope onto it (`oracleSplit_image`), which makes the region measurable and of finite volume. `OraclePolytope.integral_indicator_oraclePolytope` then integrates out one class of coordinates after another: `FiberedIntegral.integral_prod_pi` (Fubini's theorem for an integrand that factors as `g y * ∏ i, f i y (w i)`), `FiberedIntegral.indicator_fibProd` (the indicator of a fibered product is the product of the indicators of its fibers), `OraclePolytope.integral_pad`, `integral_pred` and `integral_root` (the padding labels, the private predecessors and the roots, each over its interval: `FiberedIntegral.integral_indicator_Icc_one` and `integral_indicator_Icc_mul_pow`, the latter the root integral $(b^{m+1}-a^{m+1})/(m+1)$ of `OrderedStarVolume.one_star`), and `FiberedIntegral.integral_orderedSimplex` for the anchors: the Lebesgue integral of a continuous function over the closed ordered simplex is the iterated interval integral `iterIntegral`, by induction on the dimension through `MeasurableEquiv.piFinSuccAbove`. `OracleResidue.volume_oraclePolytope` and `volumeIdentity` are Theorem F; the integrability of the closed form is carried along at each level by `FiberedIntegral.integrable_prod_pi` and `Integrable.integral_prod_left`. The volume identity holds for every finite padding type `D i` and every finite predecessor type with `# (P e) + 1 = d e` (`OraclePolytope.afterRoot_eq`).
* **Stanley's identity.** For a labelling `f : X ≃ Fin (card X)` of a finite poset, `StanleyIdentity.chamber f` is the pullback of the ordered simplex `orderedSimplex (card X) 1` under `along f`, the change of coordinates `x ↦ x ∘ f.symm`; `measurePreserving_along` and `FiberedIntegral.volume_orderedSimplex` give `volume (chamber f) = 1 / (card X)!` (`volume_chamber`). `chamber_subset_orderPolytope`: the chamber of a labelling that respects the order lies in the order polytope. `exists_chamber_mem`: every point of the order polytope lies in such a chamber — the labels are ranked by the value of the point, ties broken by a labelling that respects the order, which exists by Szpilrajn's theorem (`extend_partialOrder`) and is read off `Fintype.orderIsoFinOfCardEq`; the rank map is a bijection because it is strictly monotone for a strict weak order (`hkey`, `hFinj`). So the order polytope is the union of the chambers (`orderPolytope_eq_iUnion_biUnion`). `chamber_inter_subset`: the chambers of two distinct labellings meet only where two coordinates coincide, since otherwise the composite labelling would be monotone and a monotone bijection of `Fin n` onto itself is the identity (`eq_id_of_monotone`); such a hyperplane is a proper subspace of the finite-dimensional space of valuations and has volume zero (`volume_hyperplane`, Mathlib's `addHaar_submodule`). `measure_biUnion_finset_of_pairwise_null` adds the volumes, and `volume_orderPolytope_eq` is Theorem S; `oracle_stanleyIdentity` is its instance for the oracle poset, whose order is a partial order for forward items.
* **The correction.** The first pass defined `VolumeIdentity` with `∑ e, d e` and stated Theorem E with $K!\,(\sum d)\,e(P)$. The root integral contributes $1/d_e$ per item, so the factor is $\prod e, d_e$: `OracleResidue.sizeProduct` is the product, `volumeIdentity` proves `V * ∏ d = oracleMoment` for `V = oracleVolume`, and the unit of Theorem E is `K! * ∏ e, d e`, nonzero modulo `p` because `K < p` and every `d e` lies in `0 < d e < p` (a prime dividing a product divides a factor).
* **The network (third pass).** `PartiteClique.PartiteGraph k` has color classes `V i`, a positive code on each, injective on its class and at most `N`, and an edge set between any two classes; `IsMClique G v` picks one vertex of every class with every pair an edge; `mcliques` and `mcliqueCount` count them, and `Pair k` has $k$ choose 2 elements. `CliqueNetwork.Shape k G` names the `m` injectors by an enumeration `ord : Fin m ≃ Pair k` of the color pairs, the carry range `[0, U]` and `2 ≤ k`. An `Item` is `source`, `edge a xy`, `carry a q`, `left a x`, `right a y` or `sel i x`; `src` and `dst` number the nodes as in the record, so every item points forward (`forward`). `tag`, `payload` and `d = W * tag + payload` are those of the record. `Network` adds `B`, `C`, `H`, `W` and the inequalities `k * N ^ 2 < B`, `k * Amax < C`, `m * (1 + C) * Amax ≤ U`, `2 * m + 2 < H`, `2 * (∑ a, # (Edge a)) + 2 < H` and `∑ payload < W`, with `Amax = B * N + N ^ 2`. `Conserves net S` is load `T` on every one of the `1 + 2m + k` cuts, which `Cut.exact_load_iff` turns into supply `T` at the source and conservation of size at every internal node (`conserve_out_zero`, `conserve_node`). The size leaving or entering a node through the items of `S` is a sum over the item families (`sum_leave_inj`, `sum_enter_pair`, `sum_leave_col`, …, `outflow_eq`, `inflow_eq`).
* **The bijection (Theorem G).** `injector_nf`: at every injector the tag balance with `H > 2m + 2` forces one real edge and one carry, and the carry out of injector `a` is `U` minus the payloads of the edges chosen at the injectors up to `a` (`SerialFlowConservation.injector_normal_form`, `residual_exists_unique`, with `U_lt_W` and `payload_family_lt`). `pair_nf`: the pair node passes its edge on to exactly its two endpoints, since `split_d` separates tag and payload and `C > 2 * Amax` (`pair_role_one_of_pointwise`). `color_nf`: the color node of `i` selects one vertex, and every endpoint the node receives has its code, so it is the common vertex of those endpoints, codes being injective on a class (`color_selector_one`, `color_roles_extract`). `conserves_eq_subsetOf`: the selected vertices form a multicolored clique and `S` is their `subsetOf`. `subsetOf_conserves` and `subsetOf_injective`: the subset of a clique conserves, and two cliques give two subsets. So `conserves_iff`, and `card_conserves`: every conserving subset has `4m + k + 1` items.
* **The signed count (Theorem H).** `signedCount_eq`: the signed sum is `Finset.sum_nbij` of the sum over the multicolored cliques, of sign `(-1) ^ (4m + k + 1)`, so it is that sign times `mcliqueCount G`. The record's $k!$ times the number of $k$-cliques is this count for a $k$-partite graph whose multicolored cliques are the $k$-cliques with their vertices ordered by color; that passage is Theorem J.
* **The residue for a network (Theorem I).** `d_pos` (tags positive, payloads nonnegative), `forward`, `T_le_sinkMass` (the carries out of the last injector end at the cap and weigh `(U + 1) * W * H + U(U + 1)/2`, at least `W(H + 2m) + U` when `1 ≤ U`, using `U < W` and `2m + 2 < H`) and `sinkMass_lt` (the sink mass is at most the total size) discharge the hypotheses of `StanleyIdentity.oracleResidue_zmod` and `oracleResidue` for every network; `extensionCount_residue_zmod` and `extensionCount_residue` rewrite their signed count by Theorem H.
* **The smallest fixture.** The audit evaluates, for one anchor, one unit item to the cap, `T = 1`, `p = 5`: `signedSum = 1/20`, `signedCount = -1`, five labels, the moment identity, `normalizedMoment_reduces` at `n! = 120 = 5 * 24`, `fixture_volume` (the order polytope of the fixture has volume $1/20$) and `fixture_extensionCount` ($3! = 6$, derived from Theorem S and that volume, not by enumeration).
* **The smallest network.** Two colors with one vertex each, of code 1, joined by one edge: `fxG`. The smallest network of the record for it has `m = 1`, `B = 3`, `C = 9`, `U = 40`, `H = 5`, `W = 1000` and 47 items; the audit decides every inequality of the record (`fxNet`), proves that the one tuple is the one multicolored clique (`fixture_mcliqueCount`), that the clique's subset has seven items, and that the signed count is `-1` from Theorem H, not by enumerating $2^{47}$ subsets (`fixture_network_signedCount`); it decides `T + 1 + ∑ d = 226021` (`fixture_network_sizes`) and instantiates Theorem I for `p = 1000003`, a prime by `norm_num`.
* **The passage from $k$-cliques (Theorem J, fourth pass).** `PartiteClique.ofSimpleGraph H k` has `k` copies of the vertices of a simple graph `H`, a vertex coded by its index plus one (`N` the number of vertices), and between any two copies the pairs of distinct adjacent vertices. `isMClique_ofSimpleGraph_iff`: its multicolored cliques are the injective tuples of pairwise adjacent vertices; `isNClique_image`: their images are $k$-cliques; `fiberEquiv` and `card_fiber`: above a $k$-clique they are its enumerations by the colors, $k!$ of them; `mcliqueCount_ofSimpleGraph` sums the fibers (`Finset.card_eq_sum_card_fiberwise`). `kcliqueCount H k` is `Nat.card` of the $k$-element cliques, Mathlib's `cliqueFinset` by `kcliqueCount_eq`.
* **The explicit network and its bounds (fourth pass).** `PartiteCard`: a class has at most `N` vertices and there are at most `N ^ k` multicolored cliques. `CliqueNetworkFamilies`: a sum over the items is the sum over the six families (`sum_item`), so `card_item`, `card_le` (at most `1 + k²N² + k²(U+1) + 2k²N + kN` items), `payload_le`, `tag_le`, `d_le`, `sum_d_le`. `CliqueNetworkRadix`: `radixB = kN² + 1`, `radixA = BN + N²`, `radixC = k·Amax + 1`, `radixU = k²(1 + C)·Amax + 1` (one more than the record's, so that `U ≥ 1` also when `N = 0`), `radixH = 2k²N² + 2k² + 3`, `radixW = QP + 1`; `mkNetwork G hk` proves every inequality of the record from them, with all color pairs as injectors. `CliqueNetworkScale`: each radix is below a power of `scale k N = 2(k+1)(N+1)²` (`radixB_le` … `radixW_le`), so `mkNetwork_card_le_poly`, `mkNetwork_d_le_poly` and `mkNetwork_sum_d_le_poly` give $2^{16}(k+1)^{16}(N+1)^{32}$ items, sizes at most $2^{38}(k+1)^{38}(N+1)^{76}$ and total size at most $2^{54}(k+1)^{54}(N+1)^{108}$.
* **The prime search and the lift (fourth pass).** `PrimeSearch`: `bertrandPrime t` is the least prime in $(t, 2\max(1,t)]$ (Mathlib's `Nat.exists_prime_lt_and_le_two_mul`), `primeSeq` iterates it, and `exists_primes` gives `k` distinct primes in $(t, 2^kt]$. `ChineseRemainder`: `crtLift` is Mathlib's `Nat.chineseRemainderOfFinset`, `eq_crtLift` its uniqueness below the product. `McliqueReconstruction.mcliqueCount_eq_of_mod`: `k` primes above `N` have product above `N ^ k`, so the count is determined by its residues. `CliqueNetworkReconstruction`: `oracleUnit net p = n! / p ^ K` (`oracleUnit_spec`), `decoder net p e` multiplies `e` by `K! ∏ d`, `u⁻¹` and the sign in `ZMod p`, and `decoder_eq` (from Theorem I) shows that it returns the count modulo `p`; `primeBound net = 2 + K + (W(H + 2m) + U + 1 + ∑ d) + N`, and `mcliqueCount_eq_crtLift_of_decoder` lifts the decoded answers at `k` distinct primes above it.
* **The queries (Theorem K, fourth pass).** `CliqueNetworkQuerySize`: `oracleSize_lt` (a query poset has fewer than `(K + 1) p` labels, from `OracleResidue.oracleCard_band`), `anchorCount_mkNetwork` (`K = k ^ 2 + 1`, since `2 m = k (k - 1)`), `primeBound_mkNetwork_le` (`S ^ 56`), `oracleSize_mkNetwork_lt` (`2 ^ k S ^ 59` at a prime at most `2 ^ k S ^ 56`), and `cliqueCount_reduction`, which takes the primes of `exists_primes` above the prime bound and converts the count by Theorem J. The query posets are those of Theorem E, whose Hasse graph minus the anchors is the disjoint union of the private stars (`IntervalStarHasse.deletedHasse_exact`, for forward items).
* **The fixtures of the fourth pass.** `fixture_bertrandPrime` (the search from 100 returns 101), the lift of residues 2 and 1 modulo 3 and 5 is 11, the explicit radices of `fxG` (`U = 161`, `H = 19`, `Q = 663`, `P = 241`, `W = 159784`, by `rfl`), `primeBound fxNet = 226029` (decided), `fixture_decoder` (at `p = 1000003` the decoder returns the count 1 of the smallest network), `fixture_reduction`; and the one-edge graph `fxH` on two vertices: one 2-clique (decided), `2 = 2!` multicolored cliques of its 2-partite graph by Theorem J, and Theorem K instantiated: two queries of five anchors each.

## Fourth-pass gaps (historical, see tranche 9 above)
These are the exact gaps between the record and a single Lean theorem "counting linear extensions is #W[1]-hard for the star-modulus parameter".

1. **The parameterized complexity**: that the queries are built, the primes found and the lift computed in FPT time — the sizes are bounded in Lean by $f(k)\,\mathrm{poly}(n)$, but no machine model or running-time statement is formalized — and the treedepth $K+2$ and treewidth of the query posets; hence the resulting hardness by Hasse feedback vertex number, treedepth and treewidth. The deletion of the $K=k^2+1$ anchors to a star forest is in Lean (`deletedHasse_exact`); the graph parameters themselves are not defined there.
2. **The completeness of the promised interval-star normal form** and **the #W[P] upper bound** with a supplied Hasse feedback set: see the tranche 8 update for the checked pieces and remaining gaps.

The parameter bounds, the prime search, the Chinese remainder reconstruction and the passage from $k$-cliques to multicolored cliques were closed in the fourth pass (Theorems J and K). The combinatorial half of the first pass's list is closed in the third pass, for the network as `CliqueNetwork.Network` defines it; the two analytic gaps were closed in the second pass: the Fubini evaluation of the volume of the constructed polytope as the ordered moment of the oracle polynomial over $\prod d$ (`OracleResidue.volumeIdentity`) and Stanley's identity (`StanleyIdentity.volume_orderPolytope_eq`, `oracle_stanleyIdentity`). No theorem of the paper is conditional. The record was read end to end against the Lean that exists in the first pass; no error was found in it on paper. Checked by hand in that pass: the tag balance at the injectors (`H > 2`·cap forces one carry and one edge), the radix separations at the pair nodes ($2\,\mathrm{Amax}<C$) and the color nodes ($(k-1)\,\mathrm{Amax}<C$, with $C>k\,\mathrm{Amax}$), the variance identity forcing equal endpoint codes, the bound $S\ge 2WH>T$ from the two carries of payloads 0 and 1, the treedepth $K+2$ and height $2K+2$ of the query posets, and the bound $N^k$ on the multicolored clique count. The third pass checks in Lean the first five of these for the network as defined (`injector_nf`, `pair_nf`, `color_nf`, `T_le_sinkMass`; the equal endpoint codes through the record's local lemmas, which rest on `SelectableFlowMoments.encoded_moments_constant`, and the sink bound `T ≤ sinkMass` through all `U + 1` carries of the last injector, which include those of payloads 0 and 1); the treedepth and height of the query posets and the bound $N^k$ on the clique count remain hand-checked. The membership and upper-bound notes were read, not checked line by line.

## The record against the literature

The record's README and the PR body describe Eiben, Ganian, Kangas and Ordyniak (ESA 2016) as having "given decision W[1]-hardness by Hasse treewidth" and "explicitly left the counting-level strengthening open". Read directly, their paper is titled *Counting Linear Extensions: Parameterizations by Treewidth*; its Theorem 7 reads "#LE parameterized by the treewidth of the cover graph of the input poset does not admit an fpt algorithm unless W[1] = FPT", proved by an FPT Turing reduction from the **decision** problem Equitable Coloring[tw] with primes between $n$ and $n^2$ and a divisibility filter. They write: "because Equitable Coloring[tw] is not known to be #W[1]-hard, this does not immediately imply #W[1]-hardness for counting the number of linear extensions", and conclude: "it would also be interesting to establish whether our hardness result for #LE can be sharpened to #W[1]-hardness and to obtain matching membership results", asking in the same paragraph about "stronger parameterizations … the treedepth or even vertex cover number of the poset- or cover graph". So the counting level was settled as fixed-parameter intractability; what was left open is the #W[1]-hardness of counting and the larger parameters. The record's reduction, from the #W[1]-complete clique counting problem, is addressed to those two questions. The paper and the proof map state the corrected relation. The record's files are kept unchanged as provenance; its wording stands as received.

## Provenance and integration
Incoming draft [#194](https://github.com/derekblair/math-proofs/pull/194) at `76a8747f8d3eed2c844e0302d0791e638edc1cfb` supplied the 18-file [research record](research/reports/2026-11-29-hasse-star-forest-hardness/): the README, two further notes, nine Lean files, five Python replays and a check script. The record states that the full reduction "is written mathematics, not a single Lean theorem", makes no priority claim, and reports that the direct Google endpoint was inaccessible to it.

Merge `70e42d15f86f5bb1674c570fddc385402138a66b` has parents `76a8747f8d` and master `5833581e9cd6ad9c9cbfa30f918baccce80f3e07` (through #193). The record has tree `c46238930f191834f7f5921dd14b2d69b7c71ec6`, at that merge, at the head of the first pass, at the head of the second pass and at the head of this pass; the record's files are unchanged.

The first pass's verified Lean snapshot is `d4dbd5c891fd91d18225095575bc6224b55d3026` and its head `549a3f15e5b8dcae170ec3e634c8a7d899ede52d`: fourteen modules, with Theorem E conditional on two order-polytope identities. The second pass added `FiberedIntegral`, `OrderPolytope` and `OraclePolytope` (Theorem F), corrected the size factor and reduced Theorem E to Stanley's identity alone; its verified Lean snapshot is `a6c1fe20479d15864c9778d2229cf19980da735c`, seventeen modules, built and replayed on 19 December 2026 from 06:51:38 to 07:20:28 PST (17 modules in 369 s, `leanchecker` in 22 min 25 s), in the session scratch under `final2/`. Merge `0aec1266c3` of master `0129199622de0fe1223425348c5cbc4f51086f3b` (through #191) has parents `a6c1fe2047` and that master; its one conflict, in `lean/Mathproofs.lean`, where both sides append to the import list, was resolved as the union, this PR's block and then master's `import MathProofs.HasseTreedepth`. This pass adds `StanleyIdentity` (Theorems S and E) and extends `FiberedIntegral` (the volume of the ordered simplex and of a set of finite volume); its verified Lean snapshot is `3f01a718955533a2440d5122327d61919d383e08`, eighteen modules. (The intermediate commit `cc2eafe166` is a checkpoint of an unfinished draft of `OrderPolytope.lean` from the second pass; the verified content of every module is that of `3f01a71895`.) The third pass (20 December 2026) adds `PartiteClique`, `CliqueNetwork`, `CliqueNetworkBijection` and `CliqueNetworkResidue` and extends the audit; its verified Lean snapshot is `1d9406a414c20426dda1706f1153372b3ef9b20d`, twenty-two modules, built and replayed on 20 December 2026, with the docs at `4660f636c8`. The fourth pass (20–22 December 2026) began on another lane with `PrimeSearch` (`cf25c15e49`); that lane stopped at a usage cap and preserved its uncompiled state on the branch `lane/math-verify-194-wip-20261220` at `026a55cb29e1800e21843a7de4f899ac8d836d45`, recorded as unverified. This pass fast-forwarded the PR branch to that commit, verified it before trusting it — six of its nine new modules and the audit did not compile, and the proofs of `CliqueNetworkScale` relied on one false identity — and repaired them in `b4a974b34357a120b700589479d73fa9c3bf9803`: lemma signatures of the current Mathlib, a missing parenthesis in `decoder`, `noncomputable` marks, and the scale bounds reproved through `le_pow_succ_of_le_mul` with the statements of the bounds unchanged and the power helpers replaced. It then added `CliqueNetworkQuerySize` (the anchors, the prime bound, the query sizes and `cliqueCount_reduction`). Its verified Lean snapshot is `cf0bea1932c7ed20d6dc9070ba737d8358f498d2`, thirty-three modules, built and replayed on 22 December 2026 (below). On top of that snapshot the branch carries only commits that record the paper, the README, the proof map, `CONTENTS.md` and this file; they touch no Lean source, and the thirty-three module sources, the umbrella imports and the audit at the head are those of the snapshot.

The merge's tree differs from master's tree `2c63465f216cffa4cf6bf0e5ecc844effe025d4f` by exactly the files of this PR: the 18 record files, the 33 modules, the audit, the Hasse star forest block of `lean/Mathproofs.lean`, the proof map, the preprint directory, this file and its entry in `CONTENTS.md`. On top of the merge and the fourth pass's Lean snapshot the branch carries only the commits named above. The `lakefile.lean` needs no change: its `MathProofs` glob covers the new directory. All master entries and imports remain in place.

### The record's replays

The record's `check.sh` compiles its nine Lean files standalone and runs its five Python replays. Replayed from the archive of the first pass's verified commit `d4dbd5c891` on 17 December 2026; the record has the same tree at this head and was not replayed again. The five Python replays are pure computation with no network access and no file access beyond their siblings; under Python 3.12.3 each exited 0 with its recorded output: `serial-flow-replay` all 4,096 two-vertex-per-color tripartite graphs, clique-count histogram 0: 1 699, 1: 1 296, 2: 696, 3: 264, 4: 104, 5: 24, 6: 12, 8: 1; `interval-star-filter-replay` 120 exact grouped counts, 60 literal labelled counts, 64 positive and 35 negative signed coefficients; `independent-cut-replay` seven target and prime fixtures; `interval-factor-membership-replay` 96 labelled-ideal-to-factor comparisons; `hasse-forest-quadrature-replay` 100 exact modular quadratures, 44 with multiple anchors. The `check.sh` also compiles the nine Lean files standalone with `--root` set to the record; that compile ran from 21:13 to 22:10 PST on 17 December, every compiler start waiting for the shared lock: exit 0 for all nine files with 2.5–4.4 s of compile time each and 6.47 GiB at most, the 36 `#print axioms` lines naming only the three standard axioms or a subset of them, and the word scan empty. The same nine files, modulo import lines and the removed `#print axioms` lines, are the nine mirrored modules of the fresh build below. None of these replays supplies a premise.

## Fresh build, audit and replay
Verified on nibbles, 22 December 2026 PST, from the verified Lean snapshot `cf0bea1932`. The whole run took the exclusive `flock` on `/tmp/math-lean-build.lock` once — for an audit pre-check against the lane's development objects, the fresh build, the audit and the kernel replay — and waited 0 s for it; it held the lock for 1,755 s, from 00:33:38 to 01:02:53 PST. Each compiler start also required at least 5 GiB of available memory and the 100 GiB disk floor; the gates never delayed a start, and the least free space seen was 137,028,366,336 bytes. The lane runs in a systemd scope with `MemoryMax=4G` and `MemoryHigh=3G` over 16 GiB of zram swap; the scope recorded no OOM event.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on this machine. All nine dependency checkouts matched `lean/lake-manifest.json` revision for revision with clean tracked files. Only their library directories were on the search path. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run, with digest `5ee8ada5ce03c010a5a3df1e98cd3ad61f0bed5d1634413713ea0fcf7878acb4`, the same as in the third pass.
2. `git archive` of `cf0bea1932` (tree `b7d20b27e9316da28e7680dbce2a6063675839c9`) went into an empty directory. The 33 local sources reachable from `MathProofs.HasseStarForest.CliqueNetworkQuerySize`, the audit and the three pin files were copied from it into a second empty directory, and each of the 37 files was compared by git blob identifier with the verified commit, with no mismatch. Compiled from an empty output tree in import order, prepending only that tree to the search path. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. The 33 compiles took 170 s of wall time, 3–11 s each. All 33 module logs were empty.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true HasseStarForestAudit.lean`. Exit 0 in 4.3 s. All **178** explicit `#print axioms` queries are standard: 166 exactly `[propext, Classical.choice, Quot.sound]`, and twelve a subset of it — the nine scale bounds `CliqueNetwork.radixB_le` … `radixH_add_le` and `OraclePolytope.anchor_chain` `[propext, Quot.sound]`, `IntervalStarConstruction.pad_nonneg` `[propext, Quot.sound]` and `ItemPolynomial.capOf_of_some` `[propext]`. The audit also ran `collectAxioms` on every project declaration, private ones included, and rejected dependencies outside the standard list.
4. Ran `leanchecker --fresh -v MathProofs.HasseStarForest.CliqueNetworkQuerySize` on the new objects. This replays every constant of the entry module and its whole import closure, all 33 project modules, into an empty kernel environment. Exit 0 after 25 min 25.2 s with peak resident memory 6.94 GiB (7,281,628 KiB).
5. As a negative control, `leanchecker MathProofs.HasseStarForest.CliqueNetworkQuerySize.Missing` exited 1.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| `IntervalStarHasse` | 1 | 87 | 41 |
| `IntervalStarConstruction` | 1 | 16 | 13 |
| `IntervalPrimeFilter` | 1 | 19 | 17 |
| `IntervalStarOracleSize` | 1 | 38 | 27 |
| `OrderedStarVolume` | 1 | 25 | 15 |
| `SelectableFlowMoments` | 1 | 4 | 4 |
| `SerialFlowConservation` | 1 | 39 | 39 |
| `IntervalFactorClique` | 1 | 22 | 15 |
| `FiniteFieldQuadrature` | 1 | 17 | 14 |
| `OrderedIntegral` | 1 | 37 | 29 |
| `Cut` | 1 | 40 | 34 |
| `SignedFilter` | 1 | 12 | 9 |
| `FiberedIntegral` | 1 | 30 | 28 |
| `OrderPolytope` | 1 | 13 | 12 |
| `ItemPolynomial` | 1 | 44 | 36 |
| `OraclePolytope` | 1 | 41 | 26 |
| `OracleResidue` | 1 | 28 | 18 |
| `StanleyIdentity` | 1 | 33 | 29 |
| `PartiteClique` | 1 | 35 | 10 |
| `CliqueNetwork` | 1 | 406 | 296 |
| `CliqueNetworkBijection` | 1 | 200 | 178 |
| `CliqueNetworkResidue` | 1 | 27 | 27 |
| `PrimeSearch` | 1 | 30 | 24 |
| `ChineseRemainder` | 1 | 7 | 6 |
| `PartiteCard` | 1 | 4 | 4 |
| `McliqueOfCliques` | 1 | 31 | 26 |
| `McliqueReconstruction` | 1 | 4 | 4 |
| `CliqueNetworkReconstruction` | 1 | 28 | 24 |
| `CliqueNetworkFamilies` | 1 | 72 | 66 |
| `CliqueNetworkRadix` | 1 | 38 | 28 |
| `CliqueNetworkScale` | 1 | 69 | 68 |
| `CliqueCountReduction` | 1 | 1 | 1 |
| `CliqueNetworkQuerySize` | 1 | 22 | 22 |
| **Total** | **33** | **1519** | **1190** |

```text
modules=33 declarations=1519 theorems=1190 axioms=#[propext, Classical.choice, Quot.sound]
```

A word scan of the 33 sources and the audit found zero `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration. The word occurs in the audit only in `#print axioms` lines and the error-message strings of the sweep. `git diff --check` reports nothing, from master to the branch head.

The third pass's fresh build of `1d9406a414` (20 December 2026, 22 modules, 1,213 declarations, 917 theorems, 110 axiom prints, `leanchecker` 19 min 52.6 s) is superseded by this one; its record is kept in the third pass's session scratch.

## Paper
[Reproduction instructions](preprints/hasse-star-forest-linear-extensions/README.md) give the build. The machine has no TeX Live; the paper was built with the installed Tectonic 0.17.0 in untrusted mode from a local copy of its file bundle, with shell escape unavailable and no network. As a control of the setup, the same procedure rebuilt the committed six-page paper of the first pass, `899148ce…`, byte for byte from its TeX source (first pass). Two fresh builds of this paper with `SOURCE_DATE_EPOCH=1797552000` produced identical nine-page PDFs, equal to the committed file (fourth pass); the README procedure, run from the committed directory, is recorded in the lane's DONE report. The TeX log records no errors, no warnings and no overfull or underfull boxes. All 20 fonts are embedded Type 1C subsets. Poppler parsed and rendered every page and all nine were inspected; Ghostscript accepted the file. The diagram is unchanged. The second pass added Theorem F and restated Theorem E under Stanley's identity with the factor $\prod d$ (`2800e482…`, superseded); the third pass's versions added Theorem S, stated Theorem E without hypotheses, and added Section 3 with Theorems G, H and I and the smallest network (`aef10a17…` and `d4e92307…`, superseded); this version adds the subsection "The reconstruction" with Theorems J and K, the reconstruction fixtures, the Lean statement of Theorem K, the eleven new rows of the module map (thirty-three modules, 1519 declarations, 1190 theorems, 178 axiom prints), and restates the abstract, Section 4 and the scope to say what is now checked and what remains written; it is dated 22 December 2026. The paper grew from eight to nine pages; the leading is unchanged.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-star-forest-linear-extensions/paper.tex) | `db1087ff68e435180a93d398a1cb86acdd89c2009c9eb4acafe33054103c228d` |
| [paper.pdf](preprints/hasse-star-forest-linear-extensions/paper.pdf) | `1b90c6507cefddf3ed67035222e21bf8281e33bbb381e6cc9a14639fe137dadd` |

## Novelty and prior work

Google was queried first through a live browser, headless Chrome, on 17 December 2026 PST: thirty queries between 15:20 and 15:56 and one repeat at 20:51, combining "counting linear extensions" with "#W[1]-hard", "#W[1]-complete", "#W[1]-hardness", "W[1]-hard", "feedback vertex set", "vertex cover", "modulator", "star forest", "interval", "sparse posets", "restricted posets", with "linear extensions" and "treedepth", "multicolored clique", "order polytope" and "#W[1]", "#LE" with "#W[P]", the names of Eiben, Ganian, Kangas and Ordyniak, the phrase "sharpened to #W[1]-hardness", and the record's own phrases "Hasse star forest" and "near Hasse star forests". The first ten were sent with their first word cut off by a script fault and are recorded as such; the remaining twenty were sent as written. Three requests, at 15:30 and 15:33, were answered by the automated-traffic check and each succeeded when repeated later. Every successful request returned a results page. The screenshots, page text and extracted links are in the session scratch, with an index.

The quoted search for "counting linear extensions" with "#W[1]-hard" returned one result, a Stack Exchange question of 19 October 2016 listing counting linear extensions among problems whose decision version is easy; one of its five answers cites the classical #P-completeness, and none mentions parameterized complexity. The searches with "feedback vertex set", "treedepth", "vertex cover", "modulator", "star forest", "multicolored clique" and "order polytope" returned the anchor paper, restricted-poset #P-completeness, algorithms, and unrelated uses of the words; Google relaxed the quotes where nothing matched. No result states a #W[1]-hardness of counting linear extensions, or a hardness by the Hasse feedback vertex number, treedepth or vertex cover number.

The primary sources were then read directly.

* Eiben, Ganian, Kangas and Ordyniak, [ESA 2016](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2016.39), LIPIcs 57, 39:1–39:18, doi:10.4230/LIPIcs.ESA.2016.39, read from the Dagstuhl PDF (18 pages, SHA-256 `4686ffe62527316cba430154b5519c0820230a3fbfe72cc6315baf102c7cea61`): abstract, Section 1.1, Theorem 7, the proof outline, the concluding summary of the reduction and Section 5, quoted above. The journal record, *Algorithmica* 81 (2019) 1657–1683, doi:10.1007/s00453-018-0496-4, was confirmed in Crossref.
* Kangas, Hankala, Niinimäki and Koivisto, [Counting Linear Extensions of Sparse Posets](https://www.ijcai.org/proceedings/2016/0092.pdf), IJCAI 2016, pp. 603–609 (SHA-256 `bd32d7cee94ea4cf85d09d17674537a7631c75fcf181022d5a35a1139b0d05b9`): an $O(n^{t+4})$ algorithm by cover-graph treewidth; their conclusion asks "Does such an algorithm exist for the treewidth of the cover graph or some other poset parameter?"
* Chan and Pak, [Linear extensions of finite posets](https://arxiv.org/abs/2311.02743), arXiv:2311.02743v2, 26 February 2025; EMS Surveys in the Mathematical Sciences (2025), doi:10.4171/emss/97 (SHA-256 of the arXiv PDF `8bc8c4a0f4c5bc54d579e95aff3e38e1bb97e904ce16c9d91dec451d897c2f87`): §2.4 states $V(O_P)=e(P)/n!$ from Stanley; Theorem 12.1 lists "#LE is in FP for … posets with bounded treewidth [EGKO16]"; the survey records no parameterized hardness beyond [4].
* Stanley, [Two Poset Polytopes](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf), Discrete Comput. Geom. 1 (1986) 9–23 (SHA-256 `5e5bc631f9f36377f80c6f39d3ff19660f3d21ed16aff655960141fde9a61f28`): Theorem 4.1 and Corollary 4.2, $V(O(P))=e(P)/n!$, the identity left as a hypothesis of Theorem E.
* Dittmer and Pak, Counting linear extensions of restricted posets, Electron. J. Combin. (2020), doi:10.37236/8552, arXiv:1802.06312: #P-completeness for posets of height two, of dimension two and incidence posets, from the arXiv abstract.
* The Stack Exchange question 36794 and its five answers were read through the Stack Exchange API; the page itself refused the request.

The arXiv record was swept the same day: "counting linear extensions" returns 19 papers, with "parameterized" none, and "linear extensions" with "#W[1]" or "W[1]" returns five, three on queue layouts of posets and two on function spaces; by title and abstract none treats a parameterized hardness of counting. OpenAlex returns 34 works titled on counting linear extensions; the only parameterized hardness among them is [4]; 46 works match "linear extensions" with "#W[1]-hard", none on counting; and of the 17 works citing the journal version of [4], by title none is a parameterized hardness result for #LE. Semantic Scholar refused the request (HTTP 429) and was not used.

No priority is claimed. The reduction has not been refereed; the formalization certifies its analytic step, its combinatorial half and its reconstruction with the size bounds, not the reduction's running time. No new search was run on 18–22 December 2026: the later tranches add no claim beyond the Fubini evaluation of a polytope's volume, Stanley's identity, both classical, and the bijection, the counting identity, the bounds and the reconstruction already in the record; they add no priority wording.

## Scope
Theorems A–D, F, S and E hold for every finite item set with forward items and positive sizes, with the padding of the record; they do not depend on the network of the reduction, and none is conditional. Theorems G, H and I hold for every `CliqueNetwork.Network`: every $k$-partite graph with $k \ge 2$ and radices meeting the inequalities of the record. Theorem J holds for every simple graph on a finite vertex type and every $k$; Theorem K for every such graph and $k \ge 2$, with the explicit network `mkNetwork`. Theorem K bounds the values — the number of items, every size, the total size, the primes and the number of labels of every query — by $f(k)\,\mathrm{poly}(n)$; it does not bound running time, and the definitions involved are noncomputable (`Fintype.equivFin` enumerates the color pairs, `Nat.find` picks the primes). That the construction, the search and the lift run in FPT time is written. The hardness, completeness and upper-bound statements of the record are written. The record's replays are exact computation in Python, `[COMPUTED]`, not certified by the kernel, and are not used by any Lean proof. The treedepth and height bounds of the query posets are written. Nothing here bears on the interval orders of Theorem 12.1's remark or on approximate counting.

## Reproduction
From the verified commit, in a fresh directory holding the thirty-three sources, the audit and the pin files, with `OUT` empty and `DEPS` the colon-separated library directories of the pinned dependencies:

```bash
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0
export PATH="$TC/bin:$PATH"
while read -r m; do
  test "$(df --output=avail -B1 . | tail -1)" -gt 107374182400
  flock /tmp/math-lean-build.lock \
    env LEAN_PATH="$OUT:$DEPS" lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . \
    -o "$OUT/${m//.//}.olean" -i "$OUT/${m//.//}.ilean" "${m//.//}.lean" < /dev/null
done < modules.txt   # the thirty-three dotted module names in import order
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$OUT:$DEPS" lean --trust=0 -s 65536 -DwarningAsError=true HasseStarForestAudit.lean
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$TC/lib/lean:$OUT:$DEPS" leanchecker --fresh -v MathProofs.HasseStarForest.CliqueNetworkQuerySize
```

`modules.txt` is:

```text
MathProofs.HasseStarForest.IntervalStarHasse
MathProofs.HasseStarForest.IntervalStarConstruction
MathProofs.HasseStarForest.IntervalPrimeFilter
MathProofs.HasseStarForest.SelectableFlowMoments
MathProofs.HasseStarForest.OrderedStarVolume
MathProofs.HasseStarForest.SerialFlowConservation
MathProofs.HasseStarForest.IntervalStarOracleSize
MathProofs.HasseStarForest.IntervalFactorClique
MathProofs.HasseStarForest.FiniteFieldQuadrature
MathProofs.HasseStarForest.OrderedIntegral
MathProofs.HasseStarForest.Cut
MathProofs.HasseStarForest.SignedFilter
MathProofs.HasseStarForest.FiberedIntegral
MathProofs.HasseStarForest.OrderPolytope
MathProofs.HasseStarForest.ItemPolynomial
MathProofs.HasseStarForest.OraclePolytope
MathProofs.HasseStarForest.OracleResidue
MathProofs.HasseStarForest.StanleyIdentity
MathProofs.HasseStarForest.PartiteClique
MathProofs.HasseStarForest.CliqueNetwork
MathProofs.HasseStarForest.CliqueNetworkBijection
MathProofs.HasseStarForest.CliqueNetworkResidue
MathProofs.HasseStarForest.PrimeSearch
MathProofs.HasseStarForest.ChineseRemainder
MathProofs.HasseStarForest.PartiteCard
MathProofs.HasseStarForest.McliqueOfCliques
MathProofs.HasseStarForest.McliqueReconstruction
MathProofs.HasseStarForest.CliqueNetworkReconstruction
MathProofs.HasseStarForest.CliqueNetworkFamilies
MathProofs.HasseStarForest.CliqueNetworkRadix
MathProofs.HasseStarForest.CliqueNetworkScale
MathProofs.HasseStarForest.CliqueCountReduction
MathProofs.HasseStarForest.CliqueNetworkQuerySize
```

The record's own checks are `bash research/reports/2026-11-29-hasse-star-forest-hardness/check.sh` from the repository root.
