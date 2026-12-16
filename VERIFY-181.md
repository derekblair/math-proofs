# PR #181 · Exact polynomial-space directed TSP with a structured core

**PARTIAL.** Lean proves an attained optimum for the original directed tour problem for every supplied core size. It bounds the global-factor mask search and signed assignment in a fixed-layout Boolean model. A fixed-cut path and assignment calculation has a resource bound with an abstract mask budget. The five exponential estimates are still theorems about call counts. Uniform end-to-end bit-time and polynomial space, the outside-parameter algorithm and the specialized typed claims remain open in Lean. Keep the draft open.

[Paper](preprints/atsp-additive-core/paper.pdf) · [Source](preprints/atsp-additive-core/paper.tex) · [Proof map](lean/docs/atsp-additive-core.md) · [Library](lean/MathProofs/ATSPCore.lean) · [Audit](lean/ATSPCoreAudit.lean) · [Dossier](research/reports/2026-11-29-additive-core-tsp/README.md)

## Statements checked against the claim

The primary [factor report](research/reports/2026-11-29-additive-core-tsp/minplus-factor-core-tsp.md) has SHA-256 `7331e583979955b00b26c5abc3a1117f3a57a725153913ccb4d82d5c9f6e6259`. It asks for the optimum cost of a single Hamiltonian directed cycle in a complete loopless graph. All input weights are signed binary integers. Only internal arcs of the supplied core are constrained. The core has $p$ labels, the outside has $m$ and $n=p+m$. The factor width is $a$. Forbidden entries are allowed, with a finite attaining option on each physical arc. Any row and column shifts must also be applied to the crossing arcs. Neither unrestricted TSP nor general factor discovery is claimed.

For $n\ge 2$, $a\ge 1$ and $p\ge 2m$, the main target is deterministic time $\binom{p}{m}36^m 2^{O(\log^2(m+1))}(n+a+1)^{O(a)}\operatorname{poly}(N)$ and polynomial space in the input bit length $N$. The separate fixed-width $2^{O(m)}\operatorname{poly}(N)$ claim has no lower bound on the core fraction. In both cases the factor eligibility of a pair at a port must be the conjunction of row and column eligibility. Arbitrary independent prohibitions on individual pairs at the same port could invalidate the swap proof.

The [overlay report](research/reports/2026-11-29-additive-core-tsp/minplus-dag-core-tsp.md) permits an exceptional price on a supplied directed acyclic graph of depth $L$. Its SHA-256 is `f99dc91611a197752936050e976e3c659258ce40d07855952d9ab40d656b26f3`. The verification uses the equivalent walk condition that no walk of $L+1$ edges exists. Positive-length walks can repeat labels. A directed cycle would admit walks of arbitrary length. For a unit base with zero exceptional prices on a directed matching between disjoint sets, `matching_rank` gives a lower bound of one pure factor per matched pair. It assumes no direct option on the submatrix, zero matched prices and crossed prices at least one. The lower bound follows by adding the two crossed inequalities for a hypothetical shared factor.

### Original formal scope

The original modules establish diagonal and tilt estimates, selected strict rational comparisons, balance of typed margins, pair and triple costs at a concatenation, a shift count, triangle and rectangle identities, and local deletion arguments. In particular, `factorCost_witness` assumes an attaining factor at every position and chooses them simultaneously. `factorCost_lowerBound` assumes each available cost dominates the original charge. Neither concludes the existence of a connected optimum, a solver or a resource bound. The original files have no complete tour theorem.

### Main conclusion and hypotheses

The new entry point is [Dispatch](lean/MathProofs/ATSPCore/Dispatch.lean). For finite label and port types, `Answer w x` requires `x = some 0` at $n\le 1$. At $n>1$ it requires an actual integer, a single-cycle permutation whose sum of original prices is that integer, and a lower bound on every single-cycle permutation. It specifies the optimum **cost**. It does not return a tour.

- `factor_dispatch` assumes just the off-diagonal `Factors` promise on the supplied core. `dispatch_correct` instead assumes the supplied overlay represents the prices and has no internal walk of $L+1$ steps. Neither theorem needs an optimization oracle or an additional promise of feasible guesses.
- For $p>(L+1)m$ the streamed solver uses physical covers and signed assignment. `Stream.overlay_optimum` proves the result in this regime. `Stream.plain_optimum` directly covers $p\ge2m$, including $m=0$. `Fallback.optimum` handles arbitrary signed prices for $n>1$ using the same path recursion with one anchor and one guessed predecessor. `Fallback.calls` bounds the word calls by $(n-1)4^{n-1}(1+8n)^{\lceil\log_2 n\rceil}$. This fallback alone gives no fixed-width single-exponential bound in $m$ for large cores.
- `clamp_walks` proves that capping a binary depth at $n-1$ preserves the walk test on every subset. `clamped_failure` and `clamped_nodes` transfer the decision and search bound. `recover_spec` first tests for a core obtainable within the deletion budget when factors are supplied globally. Failure returns `none`. Success invokes one optimization on **all** labels and gives `Answer`.

### Proof of exact costs

1. **Tour and assignment.** `Tour` is a permutation with only trivial invariant cuts. `tour_iff_reaches` proves the single-cycle condition. The off-diagonal minimum in `Network.represents` includes a lower bound for every available option as well as an attaining option. For a finite nontrivial vertex type and every integer $z$, `exact_relaxation` equates the existence of a tour costing at most $z$ with the existence of a connected assignment charged at most $z$. It permits nonminimizing port choices in the reverse direction. Switching the heads of two arcs at the same port preserves price and eligibility. Cutting across two cycles strictly reduces the number of invariant cuts. The resulting tour has no physical loop. `shifts` gives the constant price correction.
2. **Pinned links.** An assignment is covered if every label lies on a segment starting at a marked emitter. `small_witness` extracts at most $|A|-1$ directed links spanning the active ports $A$ of a marked tour. `pinned_connected` applies to *any* covered assignment with the same active set and witnessed links. It allows different physical choices on the remaining links. The coverage requirement rules out separate all-direct cycles. With $p>(L+1)m$, `count_direct` and `factor_exists` exclude a mark-free permutation. `certified_iff` proves exact threshold equivalence with the resulting existential certificate. In the plain case $L=0$ and the exceptional relation is empty.
3. **Recognition.** With factors supplied globally, a retained price above a feasible factor price forces an endpoint deletion. A price strictly below all available factor prices forces an overlay arc, including when no factor is available. `Network.admits_iff` proves these tests sufficient and necessary. `Network.failure` and `Network.success` certify failure or a returned core within budget. `search_size` bounds the number of recursive calls by $(m+1)(L+2)^m$. `recognized_iff` gives the tour equivalence on the original full matrix after a successful search, subject to the same core size condition. It does not optimize on the smaller retained matrix.
4. **Midpoint recursion.** `Word.correct` is a two-way comparison for arbitrary finite-state transitions with signed integer charges and forbidden steps. A run visits every letter exactly once between its two boundary states. Given $q\le 2^k$ it equates the returned threshold decision with literal run feasibility. `Word.calls_bound` proves $4^q(1+4R)^k$ for the full recursion count with $R$ states. This isolates the combinatorial recursion from the specific encoding of paths.
5. **Physical branches.** `physical_cut` takes the rows leading to the marked core prefixes and their image columns. Their differences identify exits and sinks. The remaining core columns form the suffix set. The cut satisfies $d\le m$, $d+s\le(L+1)m$ and $2d+s\le p$. `pin_tree` and `signal_support` retain each spanning link using at most one pinned path and at most $L+3$ prescribed assignment rows. `split_exact` and `combine_components` prove both extraction from a tour and recombination of independently priced solutions. A compatible pair has additive cost, covers every label and preserves the required links.
6. **Physical word.** `Packing.encode` and `Packing.decode` remove and restore successive rows and columns of rooted paths, including the final sink and the empty cover. Costs and prescribed endpoint pairs are preserved in both directions. `Packing.state_bound` gives at most $(d+1)(q+1)$ states for $q=m+s$ letters. `Packing.solve_iff` applies the midpoint theorem to the concrete transitions.
7. **Signed assignment.** A branch prescribes the target and option of every support row, plus an emitter for each active port. Unused ports are forbidden. `matching_iff` proves that taking the cheapest eligible remaining option for each row-column pair is exact. The square assignment permits missing edges and signed costs. `Hungarian.correct` proves the threshold specification for an alternating-tree solver, including detection of an empty boundary and exact optimality from tightness and dual feasibility. This formulation needs no throughput guesses or port copies.
8. **Streaming.** `Stream.optimize_eq` identifies the depth-first evaluations with the nested finite minima. It covers fixed-size physical subsets, active port subsets, sparse sequences of links, pins and locked rows, and recursive midpoint splits. `visible_iff` and `joins_iff` justify the bounded reachability tests for link support and connectivity. `Stream.choose_eq` and `Stream.choices_eq` are value equalities. Bounds on stack frames and counts below use separate recurrences.

### Resource estimates proved in Lean

Write $h=(L+1)m$ and $k=\lceil\log_2\max(1,(L+2)m)\rceil$. `Stream.total` counts matching invocations and recursive word calls, including repeated guesses. `Stream.total_bound` aggregates over $d,s$. Its explicit multiplier on a uniform bound for the branch term is

$$
H=(m+1)(h+1)\,2(n+a+1)^{17a(L+1)}\,2^{(2k+5)k}.
$$

For each $(d,s)$, `branch` is $\binom p{d+s}\binom{d+s}d\binom md4^{m+s}$. For $2h\le p$, $d+s\le h$, $d\le m$, `tilt` proves the symbolic inequality in any linearly ordered field for any $t>0$, including real tilts. `Stream.overlay_calls` uses rational $t>0$ and gives $\binom ph4^{m+h}(1+t)^h(1+1/(4t))^m H$. `Stream.plain_calls` gives $\binom pm36^m H$ for $p\ge2m$. `depth_one` gives $\binom p{2m}(14872/75)^m$ before overhead.

| Case | Minimum core | Base on the branch term | Eventual base on the two call counts including $H$ |
|---|---:|---:|---:|
| Plain | 90% | 1.959 | 1.960 |
| Plain | 75% | 3.950 | 3.951 |
| Plain | 74.7% | 3.995 | 3.998 |
| Depth one | 85% | 3.840 | 3.841 |
| Depth one | 94% | 1.967 | 1.968 |

`Stream.reported_calls` gives each bound as a rational base raised to $n$. Write $x=\lceil\log_2(n+1)\rceil$. A sufficient condition `Room` is $x\ge 2^{20}$ and $2^{20}ax\le n$. This is a conservative asymptotic threshold. `fixed_room` proves the condition eventually for every fixed width. `eventual_room` proves it under the quantified little-o condition that for each natural $C$, eventually $C a(n)x\le n$. For $L\le1$ the overhead is then bounded by $(1+1/4096)^n$, which fits the slack in each row.

- `Stream.nodes_bound` gives $1+2n\binom nk$ for a size-$k$ subset enumeration, counting pruned calls. `Stream.traversal_bound` gives $(2+2q)4^q(1+4R)^k$ for word recursion with subset traversal and $R\ge1$ states. `Stream.word_depth` bounds the corresponding sequential depth by $1+k(q+2)$.
- If every input price and factor entry has magnitude at most $B$, `edge_bound` allows $2B$ for the matching table. `packing_bound` and `word_bound` bound a successful word result by $qB$. `tour_bound` bounds the optimum by $nB$ when the original off-diagonal prices are bounded by $B$. Missing entries use separate availability flags.
- For $r$ rows and $u$ columns, `Hungarian.history_length` bounds the number of boundary scans by $r(u+1)$, also on failure. `Hungarian.scan_bounds` bounds the absolute value of each scanned dual label, pair sum and candidate slack by strictly less than $2^{2r(u+1)+u+b+3}$ for a table bounded by $2^b$. `Hungarian.edge_scans` applies this with one extra magnitude bit for the actual matching instance. The history is a mathematical trace for the proof.

### Boolean and storage refinements

**Model.** `Circuit.compile` converts a proof of gate availability into a finite ordered instruction list with a Boolean truth table and two sources per instruction (input, prior register or constant). Truth functions of the whole instance are wire specifications. Each gate's operation and addresses are independent of that instance. `issue_exact` and `fire_exact` charge one tick and one retained register for each gate, then one tick and one register per output copy. The depth-first controller also charges bit tests and copies. `Run.seq` adds times and takes the maximum of the first peak and the second peak plus the retained bits. These are fixed-layout bounds with read-only inputs and code separate. They do not measure compilation, address arithmetic in a uniform simulator, or the work of Lean's evaluator.

**Global recognition.** Each class of input integers has $b+1$ bits, representing $[-2^b,2^b)$. `inputBits` counts the immutable input, including payloads at unavailable ports. `witness_spec` removes labels one at a time while failure persists. The final support is inclusion-minimal. The existing small-obstruction lemma therefore bounds its size by $L+2$ even on a repeated walk. `compile_oracle` implements all comparisons, walk layers and deletions on bits. Put $t=\min(L,n-1)$ with truncated subtraction, $d=\min(m,n)$ and let $g$ denote `obstructionGates n a b t`. `recognition_resources` proves that one fixed controller for these types, signed width and depth works for all input values and budgets, returning a feasible retained mask exactly when one exists. It gives

$$
\text{ticks}\le (d+1)(t+2)^d(g+8n+12),\qquad
\text{peak bits}\le g+(d+1)(4n+10).
$$

The bound includes the unsuccessful branches. `after_search` proves correctness on the full matrix. `compose_search` charges one test and, only on success, a single optimization. Given time and peak bounds $u,q$ for that continuation on feasible masks, the composite time is at most the search bound plus $1+u$ and the peak is at most the maximum of the search bound for space and $n+1+\max(1,q)$. The optimization resource premise is open.

**Guards.** `Guard.guard_resources` compiles the two predicates `Stream.treeTest` and `Stream.linkTest` on the domain of bounded-sequence guesses. It charges at most `guardFee n a` ticks and peak bits on every such input, including rejection. The ports carry the physical masks, links, pins and row prescriptions. Three cardinality tests are redundant on this domain by `small_size` and `setting_size`. The remaining tests include row visibility, jumps through a pin, active-port connectivity, emitter checks and pin endpoints. `reachBits` proves that unrolling to the ambient vertex count suffices even when the allowed mask changes. The guard theorem does not charge constructing or enumerating its inputs.

**Assignment.** `Chip.matching_resources` takes the original network data and a square row/column guess, the active-port mask and locked-row prescription. The bound `Bounded N (2^b)` includes all stored entries, even padding. `port_count` counts the input bits. The circuit computes eligibility and each cheapest available charge, then chooses the least boundary slack with deterministic ties. `reduce_correct` justifies the padded $n(n+1)$ rounds, including frozen rounds on failure. The circuit stores equality tables for the matching and every re-rooted alternative. A factor sum costs at most $2^{b+1}$ in magnitude. From a $2^k$ bound a round preserves a $2^{k+2}$ bound on all dual labels. Differences of candidate slacks have magnitude at most $6\cdot 2^k$. The signed width parameter is $B=b+1+2n(n+1)+4$. The result has $B+1$ payload bits and a separate availability bit. The upper bound `matchFee n a b` on both ticks and peak bits includes edge-table construction, all pivot and owner selections, updates, final signed accumulation and result copies. Its definition is an explicit polynomial obtained by charging all the Boolean instructions. No assignment oracle is assumed.

**Path price and combination.** `evaluation` uses a bit-valued transition table and compiled signed addition and minimum. `packed_inj` gives unique decoding on the safe range. `path_resources` constructs the entire tagged table from direct prices, flags and pins for a fixed physical cut $P$. With $q$ letters, $R$ states and $q\le 2^k$, the table occupies $nR^2(n+b+2)$ bits. Setup and retention are included. In addition to setup, `path_bill` charges at most `visits P k * pathFactor n b` ticks and `(k+1)*pathFrame n b` live bits. `path_decision` connects the result to physical routing for proper pins. `price_pair` constructs a common program for a fixed cut, with the path and matching data supplied on Boolean ports. It bounds the time and storage for summing the two prices by `pairTime` and `pairSpace`, including sign extension, addition and simultaneous storage. This prices one prescription. The midpoint control uses abstract masks with a declared `maskFee n = 6*n+6` for each local control step. There is no gate-level proof of that fee here.

### Remaining proof obligations

- **Main solver resources.** Give a uniform encoded implementation with bounded generation of the finite layouts and code, mask operations and state indices, including the cut-dependent path layout. Implement and charge the outer subset and sequence generators, construction of sparse prescriptions, shape tests, minima and fallback. Integrate the two compiled guards at the actual call sites and count every invocation, including rejected guesses. Relate their work and that of the shared path and assignment computations to the full call bounds. Bound simultaneous storage of code or generated instructions, tables, masks, indices, continuations, paths, partial assignments and all stacks. Derive the advertised main and overlay bounds in input bit length $N$.
- **Recognition composition.** Implement binary parameter decoding and clamping and uniform generation of the controller. Supply the full optimizer bound needed by `compose_search` and account for preparing its input on the original labels. The capped mask search, witness extraction and conditional composition costs above are proved.
- **Outside parameter.** Prove the streamed perfect-color construction and cost, simultaneous selection of one boundary label per bucket, the middle assignments, profile convolutions, colored-word charges and connected stitching with the claimed fixed-width $2^{O(m)}\operatorname{poly}(N)$ time and polynomial space. The sharper splitter constants in the reports require a family with $e^{k+o(k)}\operatorname{poly}(N)$ members, polynomial delay and polynomial space. The targets before the $2^{o(m)}\operatorname{poly}(N)$ factor are $(16 e^2(2a+1)^2)^m$ for factors or one-sided types and $(16(3eab)^2)^m$ for rectangular types.
- **Typed recognition.** Prove the missing-core one-sided recognizer, including the small-size potential fit, protected representative guesses, normalization at the two anchors, type-specific conflict branches, and the fixed-map triangle and rectangle sufficiency. Prove the $(a+1)^m n^{O(a)}\operatorname{poly}(N)$ search cost, the fixed-map $O^*(4^m)$ alternative and the corresponding composition bounds.
- **Restricted optimization.** The additive, rectangular and one-sided cover, matching, transport and color specializations remain written proofs. For $t\ge1$ the leading estimate to connect to those algorithms is $(2t+z)^{2m}(1+4/t^2)^p$ with $z=1,\sqrt{ab},a$ respectively, where $b$ is the column type count. Prove the profile cost $(n+1)^{O(ab)}$ or $(n+1)^{O(a^2)}$ in addition to the recursion overhead, and the rectangular streamed alternative with $2^{O(ab\log^2(n+1))}$ overhead and uniform polynomial space. At 90% core this includes the $1.85$ additive and $1.995$ eight-type time bases.

## Verification method

The submitted PR was `579e82f37d6b2d20c5caf16556eb92e91300eee9`. Merge `3fb701eceb5b788d47c797a884945b9e98ee49dc` first brought in master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through #180. During the shared build queue master advanced through #177 to `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`, integrated in `fbf9364f43d059064661d0d8e465fc6721832788`. All 31 research files were retained unchanged. No fetched scripts or Git hooks ran.

An earlier verification head was `31f914ba29fb993e4e8896ead25507088fba4dc3`. That tranche retained master through #172 (`066c1491d3c659b209224eda7c928ea11a091087`) and #140 (`d6621b1b7d4b7cec9604f5d27c483cf2ab87bdef`) in merges `703972926fa38d3f5e89202ff63b944f0b1af80b` and `aae66e36600f28cc4ea55479f23a22f3229f954f`. The revised manuscript uses the sparse row prescriptions and signed square assignment above. Literature performance claims, priority and the separate prototype programs are outside this audit.

This pass began at `e1d2c17f2d092095a271ca204b1e26ae6a6e7c16`. Merge `c8f4603215c2fecaa796e1219e82f027079348c1` retained master `b587f10d13a2a6b209d7b8a7d5fab533466c6459` through #184. The contents and Lean umbrella keep both sets of entries. The original research tree is unchanged.

### Independent finite controls

A separate signed bit simulation checked 37,448 triples at widths $b=0$ through $4$. The greedy mask search agreed with exhaustive subset and walk tests on 15,996 decisions, including all ternary arc classifications through three labels and 50 seeded graphs at each size from four through seven. It visited 38,242 nodes and made 143,337 cleanliness tests.

A separate implementation of the padded matching schedule agreed with exhaustive permutation pricing on 21,568 instances, of which 17,310 had a perfect assignment. It covered every full square matrix of dimensions zero through three with missing entries or prices $-1,+1$, and 1,800 seeded masked examples on up to nine labels with magnitudes up to $2^{128}$. It made 98,447 scans and 27,759 extensions. Repeated frozen empty boundaries count in the 14,146 empty scans. These tests check mathematical behavior independently of the compiler.

Earlier controls are retained below.

A separate implementation of the alternating-tree updates agreed with exhaustive permutation pricing on 19,893 square matrices. The test covered every matrix of dimensions zero through three with entries missing, $-1$ or $+1$, plus 25 seeded signed examples per dimension from four through eight with magnitudes up to $2^{95}$ and missing edges. It checked dual feasibility and tight alternative assignments at 83,499 steps, including 26,031 tree extensions and 4,081 empty cuts. These tests exercise a separate implementation.

In an earlier tranche a small-instance implementation enumerated ordered cover words, port assignments and admissible subsets of pinned pairs. It retained only pin sets that certified connectivity for every compatible cover. Minimum costs matched full Hamiltonian permutation enumeration on 107 problems with two through seven vertices, two ports, forbidden entries, signed costs and large magnitudes. The sample had 61 plain, 34 depth-one and 12 depth-two cases. It examined 3,920 cover words and 116,511 assignment choices. The cut test rejected 23,828 disconnected combinations. These literal enumerations do not implement the claimed fast matching solver.

A separate check compared the global-factor deletion search with exhaustive subset enumeration and iterative source removal. All 2,376 decisions agreed, with 1,529 acceptances, 847 rejections and 9,337 search nodes. Exact rational comparisons passed for all five factor and overlay thresholds and 12 typed thresholds. These are finite controls only.

### Fresh Lean verification on bakkie

Fresh archive builds on 16 December 2026 UTC used commit `3f59d4e13f3c37711f5f6228fa5b428ef9065f2f`. The subsequent changes cover only the manuscript, documentation, contents and verification record.

- Elan used the repository pin `leanprover/lean4:v4.35.0`, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine dependency checkouts matched their manifest revisions with clean tracked files.
- The two fresh builds started in separate empty output trees and used only the pinned dependency libraries and each build's own output. Each module was compiled in dependency order with `lean -R . --trust=0 -DwarningAsError=true`. All builds were serialized with `flock` on `/tmp/math-lean-build.lock` and a 100 GiB floor. Minimum available bytes were 1,632,769,200,128 for the library, 1,632,771,485,696 for the originals and 1,633,007,304,704 for the paper.
- All 97 changed Lean files have zero whole-word matches for `sorry`, `admit` and `native_decide`. The umbrella and contents retain all prior lines, adding three and two lines respectively. Compilation covered the PR family. The unrelated umbrella imports were checked by diff.
- The negative control `leanchecker -v MathProofs.ATSPCore.Missing` failed as expected. Replay of `MathProofs.ATSPCore` matched both the source and build lists. The six original modules replayed separately. Named axiom prints cover every explicit theorem and lemma. The audits check transitive axiom dependencies of every declaration in scope, including generated names. Imported dependencies and audit drivers are excluded from the declaration counts.

| Scope | Modules | Named axiom prints | Declarations | Theorem declarations | Nonstandard axioms |
|---|---:|---:|---:|---:|---:|
| Library with aggregate | 89 | 466 | 2,372 | 1,345 | 0 |
| Original modules | 6 | 26 | 85 | 63 | 0 |
| Combined | 95 | 492 | 2,457 | 1,408 | 0 |

The axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`.

### Manuscript

Two independent directories used Tectonic 0.17.0 in untrusted, cached-only mode with `SOURCE_DATE_EPOCH=1797292800`. Both renders passed `qpdf --check` and matched each other and the committed PDF byte for byte. All 15 fonts are embedded. The TeX logs have no missing characters, overfull boxes or unresolved references. The renderer emitted system Fontconfig configuration warnings. Visual inspection covered all ten pages.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 10 pages, 85,888 bytes | `f4909100ca90650d7e89f3f9296fcb2bdfb366898884a706fbd68d47e7fb6f83` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `cfa6382306d4d9458b110759ad3b5d949daab6532707845a41ba56a2257e60b0` |

## Library statements and axiom output

```text
ATSPCore.tour_iff_reaches {V : Type} [Fintype V] {σ : Equiv.Perm V} : ATSPCore.Tour σ ↔ ∀ (x y : V), ∃ n, (⇑σ)^[n] x = y
def ATSPCore.Network.represents : {V I : Type} → ATSPCore.Network V I → (V → V → ℤ) → Prop :=
fun {V I} N w =>
  ∀ (u v : V),
    u ≠ v → (∃ j, N.allowed u v j ∧ N.charge u v j = w u v) ∧ ∀ (j : Option I), N.allowed u v j → w u v ≤ N.charge u v j
def ATSPCore.Certified : {V I : Type} → [Fintype V] → ATSPCore.Network V I → ℤ → Prop :=
fun {V I} [Fintype V] N z =>
  ∃ m σ A W,
    N.valid m σ ∧
      N.total m σ ≤ z ∧
        ATSPCore.Active m A ∧
          ATSPCore.Covered m σ ∧ W.card ≤ A.card - 1 ∧ ATSPCore.Spans A W ∧ ∀ e ∈ W, ATSPCore.Link m σ e.1 e.2
ATSPCore.exact_relaxation {V I : Type} {N : ATSPCore.Network V I} [Fintype V] {w : V → V → ℤ} [Nontrivial V]
  (hw : N.represents w) (z : ℤ) :
  (∃ τ, ATSPCore.Tour τ ∧ ATSPCore.tourCost w τ ≤ z) ↔
    ∃ mark σ, N.valid mark σ ∧ ATSPCore.Connected mark σ ∧ N.total mark σ ≤ z
ATSPCore.certified_iff {V I : Type} [Fintype V] {S : Finset V} {L : ℕ} {E : V → V → Prop} {w D : V → V → ℤ}
  {N : ATSPCore.Network V I} [Nontrivial V] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (hbig : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w) (z : ℤ) :
  ATSPCore.Certified (N.overlay w S E D) z ↔ ∃ π, ATSPCore.Tour π ∧ ATSPCore.tourCost w π ≤ z
ATSPCore.recognized_iff {V I : Type} [Fintype V] {S : Finset V} {L : ℕ} {w : V → V → ℤ} {N : ATSPCore.Network V I}
  [Nontrivial V] {b : ℕ} (he : N.recognize w L b Finset.univ = some S)
  (hbig : (L + 1) * (Finset.univ \ S).card < S.card) (z : ℤ) :
  ATSPCore.Certified (N.canonical w S) z ↔ ∃ π, ATSPCore.Tour π ∧ ATSPCore.tourCost w π ≤ z
ATSPCore.Network.failure {V I : Type} (N : ATSPCore.Network V I) (w : V → V → ℤ) {L : ℕ} {S : Finset V} {m : ℕ} :
  N.recognize w L m S = none ↔ ¬∃ U, ATSPCore.Fits (N.Admits w L) S m U
ATSPCore.Network.success {V I : Type} (N : ATSPCore.Network V I) (w : V → V → ℤ) {L : ℕ} {S : Finset V} {m : ℕ}
  {U : Finset V} (he : N.recognize w L m S = some U) :
  U ⊆ S ∧ S.card ≤ U.card + m ∧ ATSPCore.starts (N.low w) U (L + 1) = ∅ ∧ (N.canonical w U).represents w
ATSPCore.search_size {V : Type} (H E : V → V → Prop) (L m : ℕ) (S : Finset V) :
  ATSPCore.nodes (ATSPCore.obstruction H E L) m S ≤ (m + 1) * (L + 2) ^ m
ATSPCore.Word.correct {V Q : Type} [Fintype Q] (w : ATSPCore.Word.Step V Q) (k : ℕ) (S : Finset V) (x y : Q) (b : ℤ)
  (hs : S.card ≤ 2 ^ k) : ATSPCore.Word.Le (ATSPCore.Word.solve w k S x y) b ↔ ATSPCore.Word.Feasible w S x y b
ATSPCore.Word.calls_bound (B k q : ℕ) : ATSPCore.Word.calls B k q ≤ 4 ^ q * (1 + 4 * B) ^ k
def ATSPCore.branch : ℕ → ℕ → ℕ → ℕ → ℚ :=
fun p m d s => ↑(p.choose (d + s)) * ↑((d + s).choose d) * ↑(m.choose d) * 4 ^ (m + s)
ATSPCore.branch_tilt {p m h d s : ℕ} (hp : 2 * h ≤ p) (hh : d + s ≤ h) (hm : d ≤ m) {t : ℚ} (ht : 0 < t) :
  ATSPCore.branch p m d s ≤ ↑(p.choose h) * 4 ^ (m + h) * (1 + t) ^ h * (1 + 1 / (4 * t)) ^ m
ATSPCore.plain747 {p m d s : ℕ} (hp : 253 * p ≥ 747 * m) (hh : d + s ≤ m) :
  ATSPCore.branch p m d s ≤ (799 / 200) ^ (m + p)
ATSPCore.overlay94 {p m d s : ℕ} (hp : 3 * p ≥ 47 * m) (hh : d + s ≤ 2 * m) (hm : d ≤ m) :
  ATSPCore.branch p m d s ≤ (1967 / 1000) ^ (m + p)
ATSPCore.physical_cut {V I : Type} {N : ATSPCore.Network V I} {S : Finset V} {σ : Equiv.Perm V} {m : V → Option I}
  {E : V → V → Prop} {D w : V → V → ℤ} {L : ℕ} [Fintype V] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (hv : (N.overlay w S E D).valid m σ) : ∃ P, P.Shape S L ∧ ATSPCore.Matching (N.overlay w S E D) P m ⇑σ
ATSPCore.split_exact {V I : Type} [Fintype V] {N : ATSPCore.Network V I} {S : Finset V} {E : V → V → Prop}
  {D w : V → V → ℤ} {L : ℕ} [Nontrivial V] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w) (z : ℤ) :
  ATSPCore.SplitCost (N.overlay w S E D) S L z ↔ ∃ τ, ATSPCore.Tour τ ∧ ATSPCore.tourCost w τ ≤ z
ATSPCore.signal_support {V I : Type} [Fintype V] {P : ATSPCore.Parts V} {N : ATSPCore.Network V I} {m : V → Option I}
  {i : I} {v : V} {S : Finset V} {E : V → V → Prop} {D w : V → V → ℤ} {L : ℕ} {f : V → V} {B : Finset (V × V)}
  (shape : P.Shape S L) (hd : ATSPCore.starts E S (L + 1) = ∅) (h : ATSPCore.Matching (N.overlay w S E D) P m f)
  (s : ATSPCore.Signal P m f B i v) :
  ∃ H ⊆ P.R, v ∈ H ∧ H.card ≤ L + 3 ∧ ∀ (P' : ATSPCore.Parts V), H ⊆ P'.R → ATSPCore.Signal P' m f B i v
ATSPCore.Packing.solve_iff {V I : Type} {es : List V} [Fintype V] (N : ATSPCore.Network V I) (P : ATSPCore.Parts V)
  (B : Finset (V × V)) (e : ATSPCore.Word.Order P.exits es) (proper : ATSPCore.Proper P B) (k : ℕ)
  (size : P.letters.card ≤ 2 ^ k) (d : ℤ) :
  ATSPCore.Word.Le (ATSPCore.Packing.solve N P B es k) d ↔ ATSPCore.Routed N P B d
ATSPCore.Hungarian.correct {V : Type} {R U : Finset V} (sq : R.card = U.card) (w : ATSPCore.Hungarian.Table V) (c : ℤ) :
  ATSPCore.Word.Le (ATSPCore.Hungarian.solve R U w) c ↔ ATSPCore.Perfect R U w c
def ATSPCore.solve : {V I : Type} → [Fintype V] → [Fintype I] → ATSPCore.Network V I → Finset V → ℕ → ℕ → Option ℤ :=
fun {V I} [Fintype V] [Fintype I] N S L k =>
  have m := (Finset.univ \ S).card;
  have h := (L + 1) * m;
  ATSPCore.Word.best (Finset.range (m + 1)) fun d =>
    ATSPCore.Word.best (Finset.range (h + 1 - d)) fun s =>
      ATSPCore.Word.best (ATSPCore.cutsOf S d s) fun P => ATSPCore.priceCut N S P L k
ATSPCore.solver_correct {V I : Type} [Fintype V] [Fintype I] {N : ATSPCore.Network V I} {S : Finset V}
  {E : V → V → Prop} {D w : V → V → ℤ} {L k : ℕ} [Nontrivial V] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w)
  (levels : (L + 2) * (Finset.univ \ S).card ≤ 2 ^ k) (z : ℤ) :
  ATSPCore.Word.Le (ATSPCore.solve (N.overlay w S E D) S L k) z ↔ ∃ τ, ATSPCore.Tour τ ∧ ATSPCore.tourCost w τ ≤ z
ATSPCore.solver_recognized {V I : Type} [Fintype V] [Fintype I] {N : ATSPCore.Network V I} {S : Finset V}
  {w : V → V → ℤ} {L k : ℕ} [Nontrivial V] {b : ℕ} (he : N.recognize w L b Finset.univ = some S)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (levels : (L + 2) * (Finset.univ \ S).card ≤ 2 ^ k) (z : ℤ) :
  ATSPCore.Word.Le (ATSPCore.solve (N.canonical w S) S L k) z ↔ ∃ τ, ATSPCore.Tour τ ∧ ATSPCore.tourCost w τ ≤ z
ATSPCore.candidate_bound (V I : Type) [Fintype V] [Fintype I] (L : ℕ) :
  ATSPCore.candidates V I L ≤ ATSPCore.extras (Fintype.card V) (Fintype.card I) L
ATSPCore.layer_bound {V : Type} [Fintype V] (S : Finset V) (d s L k : ℕ) :
  ↑(∑ P ∈ ATSPCore.cutsOf S d s with P.Shape S L, ATSPCore.visits P k) ≤
    ATSPCore.branch S.card (Finset.univ \ S).card d s * ↑(ATSPCore.visitFactor (Finset.univ \ S).card s k)
ATSPCore.Hungarian.build_bound {V : Type} {R U : Finset V} {w : ATSPCore.Hungarian.Table V} {b : ℤ}
  {a : ATSPCore.Hungarian.Plan V} {l : List V} (price : ATSPCore.Hungarian.Priced R U w b) (hb : 0 ≤ b) (nd : l.Nodup)
  (sub : l.toFinset ⊆ R) (he : ATSPCore.Hungarian.build w U l = some a) :
  ATSPCore.Hungarian.Within R U a.d (4 ^ (l.length * (U.card + 1)) * ((↑U.card + 1) * b))
def ATSPCore.Factors : {V I : Type} → ATSPCore.Network V I → Finset V → (V → V → ℤ) → Prop :=
fun {V I} N S w =>
  ∀ u ∈ S,
    ∀ v ∈ S,
      u ≠ v →
        (∃ i, N.emit u i ∧ N.accept i v ∧ N.F u i + N.K i v = w u v) ∧
          ∀ (i : I), N.emit u i → N.accept i v → w u v ≤ N.F u i + N.K i v
def ATSPCore.Minimum : {V : Type} → [Fintype V] → (V → V → ℤ) → Option ℤ → Prop :=
fun {V} [Fintype V] w answer =>
  ∃ z,
    answer = some z ∧
      (∃ σ, ATSPCore.Tour σ ∧ ATSPCore.tourCost w σ = z) ∧
        ∀ (σ : Equiv.Perm V), ATSPCore.Tour σ → z ≤ ATSPCore.tourCost w σ
ATSPCore.plain_minimum {V I : Type} {N : ATSPCore.Network V I} {S : Finset V} {w : V → V → ℤ} [Fintype V] [Nontrivial V]
  [Fintype I] (h : ATSPCore.Factors N S w) (hp : 2 * (Finset.univ \ S).card ≤ S.card) :
  ATSPCore.Minimum w (ATSPCore.solve (N.overlay w S (fun x x_1 => False) w) S 0 (ATSPCore.levels S 0))
ATSPCore.solver_minimum {V I : Type} {N : ATSPCore.Network V I} {S : Finset V} {w D : V → V → ℤ} {E : V → V → Prop}
  {L : ℕ} [Fintype V] [Nontrivial V] [Fintype I] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w) :
  ATSPCore.Minimum w (ATSPCore.solve (N.overlay w S E D) S L (ATSPCore.levels S L))
ATSPCore.Stream.plain_optimum {V I : Type} [Fintype V] [Fintype I] [Nontrivial V] {N : ATSPCore.Network V I}
  {S : Finset V} {w : V → V → ℤ} (h : ATSPCore.Factors N S w) (hp : 2 * (Finset.univ \ S).card ≤ S.card) :
  ATSPCore.Minimum w (ATSPCore.Stream.optimize (N.overlay w S (fun x x_1 => False) w) S 0)
ATSPCore.Stream.overlay_optimum {V I : Type} [Fintype V] [Fintype I] [Nontrivial V] {N : ATSPCore.Network V I}
  {S : Finset V} {w D : V → V → ℤ} {E : V → V → Prop} {L : ℕ} (hd : ATSPCore.starts E S (L + 1) = ∅)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w) :
  ATSPCore.Minimum w (ATSPCore.Stream.optimize (N.overlay w S E D) S L)
ATSPCore.Stream.optimize_eq {V I : Type} [Fintype V] [Fintype I] (N : ATSPCore.Network V I) (S : Finset V) (L : ℕ) :
  ATSPCore.Stream.optimize N S L = ATSPCore.solve N S L (ATSPCore.levels S L)
ATSPCore.Stream.plain_calls {V : Type} [Fintype V] (I : Type) [Fintype I] [Nonempty V] (S : Finset V)
  (hp : 2 * (Finset.univ \ S).card ≤ S.card) :
  have m := (Finset.univ \ S).card;
  ↑(ATSPCore.Stream.total I S 0) ≤
    ↑(S.card.choose m) * 36 ^ m * ↑(ATSPCore.Stream.overhead (Fintype.card V) m (Fintype.card I) 0)
ATSPCore.Stream.overlay_calls {V : Type} [Fintype V] (I : Type) [Fintype I] [Nonempty V] (S : Finset V) (L : ℕ)
  (hp : 2 * ((L + 1) * (Finset.univ \ S).card) ≤ S.card) {t : ℚ} (ht : 0 < t) :
  have m := (Finset.univ \ S).card;
  have h := (L + 1) * m;
  ↑(ATSPCore.Stream.total I S L) ≤
    ↑(S.card.choose h) * 4 ^ (m + h) * (1 + t) ^ h * (1 + 1 / (4 * t)) ^ m *
      ↑(ATSPCore.Stream.overhead (Fintype.card V) m (Fintype.card I) L)
ATSPCore.Stream.traversal_bound {B : ℕ} (hb : 1 ≤ B) (k q : ℕ) :
  ATSPCore.Stream.events B k q ≤ (2 + 2 * q) * (4 ^ q * (1 + 4 * B) ^ k)
ATSPCore.Stream.word_depth (k q : ℕ) : ATSPCore.Stream.wordDepth k q ≤ 1 + k * (q + 2)
ATSPCore.tilt {p m h d s : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (hp : 2 * h ≤ p)
  (hh : d + s ≤ h) (hm : d ≤ m) {t : K} (ht : 0 < t) :
  ↑(ATSPCore.branch p m d s) ≤ ↑(p.choose h) * 4 ^ (m + h) * (1 + t) ^ h * (1 + 1 / (4 * t)) ^ m
def ATSPCore.Stream.Room : ℕ → ℕ → Prop :=
fun n a => 1048576 ≤ Nat.clog 2 (n + 1) ∧ 1048576 * a * Nat.clog 2 (n + 1) ≤ n
ATSPCore.Stream.eventual_room (f : ℕ → ℕ) (hf : ∀ (C : ℕ), ∃ N, ∀ n ≥ N, C * f n * Nat.clog 2 (n + 1) ≤ n) :
  ∃ N, ∀ n ≥ N, ATSPCore.Stream.Room n (f n)
ATSPCore.Stream.fixed_room (a : ℕ) : ∃ N, ∀ n ≥ N, ATSPCore.Stream.Room n a
ATSPCore.Stream.reported_calls {V : Type} [Fintype V] [Nonempty V] (I : Type) [Fintype I] (S : Finset V)
  (h : ATSPCore.Stream.Room (Fintype.card V) (Fintype.card I)) :
  have p := S.card;
  have m := (Finset.univ \ S).card;
  have n := Fintype.card V;
  (9 * m ≤ p → ↑(ATSPCore.Stream.total I S 0) ≤ (1960 / 1000) ^ n) ∧
    (3 * m ≤ p → ↑(ATSPCore.Stream.total I S 0) ≤ (3951 / 1000) ^ n) ∧
      (747 * m ≤ 253 * p → ↑(ATSPCore.Stream.total I S 0) ≤ (3998 / 1000) ^ n) ∧
        (17 * m ≤ 3 * p → ↑(ATSPCore.Stream.total I S 1) ≤ (3841 / 1000) ^ n) ∧
          (47 * m ≤ 3 * p → ↑(ATSPCore.Stream.total I S 1) ≤ (1968 / 1000) ^ n)
ATSPCore.clamp_walks {V : Type} (E : V → V → Prop) (S : Finset V) {n : ℕ} (hs : S.card ≤ n) (L : ℕ) :
  ATSPCore.starts E S (min L (n - 1) + 1) = ATSPCore.starts E S (L + 1)
ATSPCore.clamped_failure {V I : Type} (S : Finset V) [Fintype V] (N : ATSPCore.Network V I) (w : V → V → ℤ) (L m : ℕ) :
  N.recognize w (ATSPCore.cap V L) m S = none ↔ ¬∃ U, ATSPCore.Fits (N.Admits w L) S m U
ATSPCore.clamped_nodes {V I : Type} (S : Finset V) [Fintype V] (N : ATSPCore.Network V I) (w : V → V → ℤ) (L m : ℕ) :
  ATSPCore.nodes (ATSPCore.obstruction (N.high w) (N.low w) (ATSPCore.cap V L)) m S ≤ (m + 1) * (L + 2) ^ m
ATSPCore.Fallback.optimum {V : Type} [Fintype V] (w : V → V → ℤ) (a : V) [Nontrivial V] :
  ATSPCore.Minimum w (ATSPCore.Fallback.solve w a)
ATSPCore.Fallback.calls {V : Type} [Fintype V] (a : V) :
  have n := Fintype.card V;
  have k := Nat.clog 2 n;
  ∑ b ∈ Finset.univ.erase a, ATSPCore.visits (ATSPCore.Fallback.cut a b) k ≤
    (n - 1) * (4 ^ (n - 1) * (1 + 4 * (2 * n)) ^ k)
def ATSPCore.Answer : {V : Type} → [Fintype V] → (V → V → ℤ) → Option ℤ → Prop :=
fun {V} [Fintype V] w x => if 1 < Fintype.card V then ATSPCore.Minimum w x else x = some 0
def ATSPCore.dispatch : {V I : Type} →
  [Fintype V] →
    [Fintype I] → ATSPCore.Network V I → (V → V → ℤ) → Finset V → ℕ → (V → V → Prop) → (V → V → ℤ) → Option ℤ :=
fun {V I} [Fintype V] [Fintype I] N w S L E D =>
  if h : 1 < Fintype.card V then
    if (ATSPCore.cap V L + 1) * (Finset.univ \ S).card < S.card then
      ATSPCore.Stream.optimize (N.overlay w S E D) S (ATSPCore.cap V L)
    else ATSPCore.Fallback.solve w (Classical.choice ⋯)
  else some 0
ATSPCore.dispatch_correct {V I : Type} [Fintype V] [Fintype I] (N : ATSPCore.Network V I) (w : V → V → ℤ) {S : Finset V}
  {L : ℕ} {E : V → V → Prop} {D : V → V → ℤ} (hd : ATSPCore.starts E S (L + 1) = ∅)
  (hw : (N.overlay w S E D).represents w) : ATSPCore.Answer w (ATSPCore.dispatch N w S L E D)
ATSPCore.factor_dispatch {V I : Type} [Fintype V] [Fintype I] (N : ATSPCore.Network V I) (w : V → V → ℤ) {S : Finset V}
  (h : ATSPCore.Factors N S w) : ATSPCore.Answer w (ATSPCore.dispatch N w S 0 (fun x x_1 => False) w)
def ATSPCore.recover : {V I : Type} →
  [Fintype V] → [Fintype I] → ATSPCore.Network V I → (V → V → ℤ) → ℕ → ℕ → Option ℤ :=
fun {V I} [Fintype V] [Fintype I] N w L m =>
  (N.recognize w (ATSPCore.cap V L) m Finset.univ).bind fun S => ATSPCore.dispatch N w S L (N.low w) w
ATSPCore.recover_spec {V I : Type} [Fintype V] [Fintype I] (N : ATSPCore.Network V I) (w : V → V → ℤ) (L m : ℕ) :
  if ∃ S, ATSPCore.Fits (N.Admits w L) Finset.univ m S then ATSPCore.Answer w (ATSPCore.recover N w L m)
  else ATSPCore.recover N w L m = none
ATSPCore.Hungarian.history_length {V : Type} {l : List V} (w : ATSPCore.Hungarian.Table V) (U : Finset V)
  (nd : l.Nodup) : (ATSPCore.Hungarian.history w U l).length ≤ l.length * (U.card + 1)
ATSPCore.Hungarian.history_bound {V : Type} {R U : Finset V} {w : ATSPCore.Hungarian.Table V} {l : List V} {b : ℤ}
  (price : ATSPCore.Hungarian.Priced R U w b) (hb : 0 ≤ b) (nd : l.Nodup) (sub : l.toFinset ⊆ R)
  (z : ATSPCore.Hungarian.Tree V) :
  z ∈ ATSPCore.Hungarian.history w U l →
    ATSPCore.Hungarian.Within R U z.d (4 ^ (l.length * (U.card + 1)) * ((↑U.card + 1) * b))
def ATSPCore.Hungarian.scanBits : ℕ → ℕ → ℕ → ℕ :=
fun r u b => 2 * (r * (u + 1)) + u + b + 3
ATSPCore.Hungarian.scan_bounds {V : Type} {R U : Finset V} {w : ATSPCore.Hungarian.Table V} (b : ℕ)
  (price : ATSPCore.Hungarian.Priced R U w (2 ^ b)) {z : ATSPCore.Hungarian.Tree V}
  (hz : z ∈ ATSPCore.Hungarian.history w U R.toList) :
  have K := 2 ^ ATSPCore.Hungarian.scanBits R.card U.card b;
  ∀ x ∈ R, ∀ y ∈ U, |z.d.p x| < K ∧ |z.d.q y| < K ∧ |z.d.p x + z.d.q y| < K ∧ |ATSPCore.Hungarian.slack w z (x, y)| < K
ATSPCore.Hungarian.edge_scans {V I : Type} [Fintype I] {N : ATSPCore.Network V I} (b : ℕ)
  (h : ATSPCore.Bounded N (2 ^ b)) (P : ATSPCore.Parts V) (A : Finset I) (H : Finset V) (r : V → Option I) (t : V → V) :
  have w := ATSPCore.edgeCost N P A H r t;
  have log := ATSPCore.Hungarian.history w P.U P.R.toList;
  log.length ≤ P.R.card * (P.U.card + 1) ∧
    ∀ z ∈ log,
      ∀ x ∈ P.R,
        ∀ y ∈ P.U, |ATSPCore.Hungarian.slack w z (x, y)| < 2 ^ ATSPCore.Hungarian.scanBits P.R.card P.U.card (b + 1)
structure ATSPCore.Circuit.Net (I O : Type) : Type
number of parameters: 2
fields:
  ATSPCore.Circuit.Net.ops : List (ATSPCore.Circuit.Instruction I)
  ATSPCore.Circuit.Net.read : O → ATSPCore.Circuit.Pin I
  ATSPCore.Circuit.Net.ok : ATSPCore.Circuit.ordered self.ops
  ATSPCore.Circuit.Net.valid : ∀ (o : O), ATSPCore.Circuit.Pin.valid self.ops.length (self.read o)
constructor:
  ATSPCore.Circuit.Net.mk {I O : Type} (ops : List (ATSPCore.Circuit.Instruction I)) (read : O → ATSPCore.Circuit.Pin I)
    (ok : ATSPCore.Circuit.ordered ops) (valid : ∀ (o : O), ATSPCore.Circuit.Pin.valid ops.length (read o)) :
    ATSPCore.Circuit.Net I O
ATSPCore.Circuit.compile {I O X : Type} (x : X → I → Bool) (y : X → O → Prop) {k : ℕ}
  (h : ATSPCore.Circuit.Makes (ATSPCore.Circuit.given x) k (Set.range fun o z => y z o)) :
  ∃ c, c.ops.length ≤ k ∧ ∀ (z : X) (o : O), c.run (x z) o = true ↔ y z o
structure ATSPCore.Circuit.Instance (V I : Type) (b : ℕ) : Type
number of parameters: 3
fields:
  ATSPCore.Circuit.Instance.N : ATSPCore.Network V I
  ATSPCore.Circuit.Instance.w : V → V → ℤ
  ATSPCore.Circuit.Instance.price : ∀ (u v : V), ATSPCore.Circuit.fits (self.w u v) b
  ATSPCore.Circuit.Instance.row : ∀ (u : V) (i : I), ATSPCore.Circuit.fits (self.N.F u i) b
  ATSPCore.Circuit.Instance.col : ∀ (i : I) (v : V), ATSPCore.Circuit.fits (self.N.K i v) b
constructor:
  ATSPCore.Circuit.Instance.mk {V I : Type} {b : ℕ} (N : ATSPCore.Network V I) (w : V → V → ℤ)
    (price : ∀ (u v : V), ATSPCore.Circuit.fits (w u v) b) (row : ∀ (u : V) (i : I), ATSPCore.Circuit.fits (N.F u i) b)
    (col : ∀ (i : I) (v : V), ATSPCore.Circuit.fits (N.K i v) b) : ATSPCore.Circuit.Instance V I b
ATSPCore.Circuit.compile_oracle (V I : Type) [Fintype V] [Fintype I] (b L : ℕ) :
  ∃ c,
    c.ops.length ≤ ATSPCore.Circuit.obstructionGates (Fintype.card V) (Fintype.card I) b L ∧
      ∀ (a : ATSPCore.Circuit.Instance V I b) (S : Finset V),
        ATSPCore.Circuit.Net.run c (ATSPCore.Circuit.load (a, S)) =
          ATSPCore.Circuit.vector (ATSPCore.Circuit.emitted a L S)
def ATSPCore.Circuit.searchBits : {V I : Type} →
  [Fintype V] →
    {b : ℕ} →
      ATSPCore.Circuit.Engine V I b →
        (ATSPCore.Circuit.Address V I b → Bool) → ℕ → ATSPCore.Circuit.Run (Option (ATSPCore.Circuit.Mask V)) :=
fun {V I} [Fintype V] {b} c x m => ATSPCore.Circuit.traverse c x (min m (Fintype.card V)) fun x => true
def ATSPCore.Circuit.SearchAnswer : {V I : Type} →
  [Fintype V] → {b : ℕ} → ATSPCore.Circuit.Instance V I b → ℕ → ℕ → Option (ATSPCore.Circuit.Mask V) → Prop :=
fun {V I} [Fintype V] {b} a L m x =>
  match x with
  | none => ¬∃ S, ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S
  | some u => ∃ S, u = ATSPCore.Circuit.vector S ∧ ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S
def ATSPCore.Circuit.time : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n g L m => (m + 1) * (L + 2) ^ m * ATSPCore.Circuit.localTicks n g
def ATSPCore.Circuit.live : ℕ → ℕ → ℕ → ℕ :=
fun n g m => g + (m + 1) * (4 * n + 10)
ATSPCore.Circuit.recognition_resources (V I : Type) [Fintype V] [Fintype I] (b L : ℕ) :
  have n := Fintype.card V;
  have t := ATSPCore.cap V L;
  have g := ATSPCore.Circuit.obstructionGates n (Fintype.card I) b t;
  ∃ c,
    c.ops.length ≤ g ∧
      ∀ (a : ATSPCore.Circuit.Instance V I b) (m : ℕ),
        have r := ATSPCore.Circuit.searchBits c (ATSPCore.Circuit.fields a) m;
        ATSPCore.Circuit.SearchAnswer a L m r.value ∧
          r.ticks ≤ ATSPCore.Circuit.time n g t (min m n) ∧ r.peak ≤ ATSPCore.Circuit.live n g (min m n)
ATSPCore.Circuit.after_search {V I : Type} [Fintype V] {b L m : ℕ} {a : ATSPCore.Circuit.Instance V I b} [Fintype I]
  {r : Option (ATSPCore.Circuit.Mask V)} (h : ATSPCore.Circuit.SearchAnswer a L m r) :
  if ∃ S, ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S then
    ATSPCore.Answer a.w (ATSPCore.Circuit.optimizeAfter a L r)
  else ATSPCore.Circuit.optimizeAfter a L r = none
ATSPCore.Circuit.build_arithmetic (b : ℕ) : Nonempty (ATSPCore.Circuit.Arithmetic b)
ATSPCore.Circuit.packed_inj {b : ℕ} {x y : Option ℤ} (a : ATSPCore.Circuit.Safe b x) (d : ATSPCore.Circuit.Safe b y)
  (h : ATSPCore.Circuit.packed b x = ATSPCore.Circuit.packed b y) : x = y
ATSPCore.Circuit.select_bound {V : Type} {b t s : ℕ} (c : ATSPCore.Circuit.Arithmetic b) (n : ℕ) (S : Finset V) (k : ℕ)
  (f : Finset V → ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar b)) (g : Finset V → Option ℤ)
  (h : ∀ A ⊆ S, A.card = k → ATSPCore.Circuit.Models (f A) (g A) t s) :
  ATSPCore.Circuit.Models (ATSPCore.Circuit.select c n S.toList k f) (ATSPCore.Word.best (Finset.powersetCard k S) g)
    (ATSPCore.Stream.nodes S.card k * ATSPCore.Circuit.splitFee n b + S.card.choose k * t)
    ((S.card + 1) * ATSPCore.Circuit.splitFee n b + s)
ATSPCore.Circuit.evaluation {V Q : Type} {b n : ℕ} {w : ATSPCore.Word.Step V Q} {M : ℤ} [Fintype Q] [Nonempty Q]
  (c : ATSPCore.Circuit.Arithmetic b) (h : ATSPCore.StepBound w M) (pos : 0 ≤ M) (width : ↑n * M < 2 ^ b) (S : Finset V)
  (size : S.card ≤ n) (k : ℕ) (levels : S.card ≤ 2 ^ k) (x y : Q) :
  have R := Fintype.card Q;
  ATSPCore.Circuit.Models (ATSPCore.Circuit.evaluate c n (ATSPCore.Circuit.encodeStep b w) k S x y)
    (ATSPCore.Word.solve w k S x y) (ATSPCore.Circuit.wordTime n R b k S.card) (ATSPCore.Circuit.wordSpace n R b k)
ATSPCore.Circuit.path_bill {V I : Type} [Fintype V] {b k : ℕ} {N : ATSPCore.Network V I}
  (h : ATSPCore.Bounded N (2 ^ b)) (P : ATSPCore.Parts V) (B : Finset (V × V))
  (c : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b)) (size : P.letters.card ≤ 2 ^ k) :
  have n := Fintype.card V;
  ATSPCore.Circuit.Models (ATSPCore.Circuit.pricePaths P B N c k) (ATSPCore.Stream.pathCost N P B k)
    (ATSPCore.visits P k * ATSPCore.Circuit.pathFactor n b) ((k + 1) * ATSPCore.Circuit.pathFrame n b)
ATSPCore.Circuit.path_decision {V I : Type} [Fintype V] {b k : ℕ} {N : ATSPCore.Network V I}
  (h : ATSPCore.Bounded N (2 ^ b)) (P : ATSPCore.Parts V) {B : Finset (V × V)} (proper : ATSPCore.Proper P B)
  (c : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b)) (size : P.letters.card ≤ 2 ^ k)
  (d : ℤ) :
  (∃ z,
      ATSPCore.Circuit.Safe (ATSPCore.Circuit.pathWidth (Fintype.card V) b) z ∧
        (ATSPCore.Circuit.pricePaths P B N c k).value =
            ATSPCore.Circuit.packed (ATSPCore.Circuit.pathWidth (Fintype.card V) b) z ∧
          ATSPCore.Word.Le z d) ↔
    ATSPCore.Routed N P B d
ATSPCore.Circuit.compose_search {V I : Type} [Fintype V] {b L m : ℕ} [Fintype I] {a : ATSPCore.Circuit.Instance V I b}
  {r : ATSPCore.Circuit.Run (Option (ATSPCore.Circuit.Mask V))} {t p u q : ℕ}
  (h : ATSPCore.Circuit.SearchAnswer a L m r.value) (rt : r.ticks ≤ t) (rp : r.peak ≤ p)
  (f : ATSPCore.Circuit.Mask V → ATSPCore.Circuit.Run (Option ℤ))
  (ok :
    ∀ (S : Finset V),
      ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S →
        (f (ATSPCore.Circuit.vector S)).value = ATSPCore.dispatch a.N a.w S L (a.N.low a.w) a.w ∧
          (f (ATSPCore.Circuit.vector S)).ticks ≤ u ∧ (f (ATSPCore.Circuit.vector S)).peak ≤ q) :
  have z := ATSPCore.Circuit.resume r f;
  (if ∃ S, ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S then ATSPCore.Answer a.w z.value else z.value = none) ∧
    z.ticks ≤ t + 1 + u ∧ z.peak ≤ max p (Fintype.card V + 1 + max 1 q) ∧ (r.value = none → z.ticks = r.ticks + 1)
ATSPCore.Circuit.build_table {V : Type} [Fintype V] (I : Type) (P : ATSPCore.Parts V) (b B : ℕ) :
  ∃ c, ATSPCore.Circuit.Builds I c
ATSPCore.Circuit.path_resources {V : Type} [Fintype V] {b k : ℕ} (I : Type) {P : ATSPCore.Parts V}
  {c : ATSPCore.Circuit.Builder P b (ATSPCore.Circuit.pathWidth (Fintype.card V) b)} (h : ATSPCore.Circuit.Builds I c)
  (u : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b)) (d : ATSPCore.Circuit.Roads V I b)
  (size : P.letters.card ≤ 2 ^ k) :
  ATSPCore.Circuit.Models (ATSPCore.Circuit.pathRun P c u k (ATSPCore.Circuit.roadInput d))
    (ATSPCore.Stream.pathCost d.N P d.pins k)
    (ATSPCore.Circuit.setupTicks (Fintype.card V) (ATSPCore.Circuit.pathWidth (Fintype.card V) b) +
      ATSPCore.visits P k * ATSPCore.Circuit.pathFactor (Fintype.card V) b)
    (ATSPCore.Circuit.setupTicks (Fintype.card V) (ATSPCore.Circuit.pathWidth (Fintype.card V) b) +
      (k + 1) * ATSPCore.Circuit.pathFrame (Fintype.card V) b)
ATSPCore.Circuit.combined {b B t p u q : ℕ} {r : ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar b)}
  {s : ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar B)} {x y : Option ℤ}
  (c : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.joinedWidth b B)) (a : ATSPCore.Circuit.Models r x t p)
  (d : ATSPCore.Circuit.Models s y u q) :
  have w := ATSPCore.Circuit.joinedWidth b B;
  ATSPCore.Circuit.Models (ATSPCore.Circuit.together c r s) (ATSPCore.Word.combine x y)
    (t + u + ATSPCore.Circuit.unitCost w) (max p q + 2 * (w + 2) + ATSPCore.Circuit.unitCost w)
def ATSPCore.Circuit.pairTime : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n a b calls =>
  ATSPCore.Chip.matchFee n a b +
      (ATSPCore.Circuit.setupTicks n (ATSPCore.Circuit.pathWidth n b) + calls * ATSPCore.Circuit.pathFactor n b) +
    ATSPCore.Circuit.unitCost (ATSPCore.Circuit.combinedWidth n b)
def ATSPCore.Circuit.pairSpace : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n a b k =>
  max (ATSPCore.Chip.matchFee n a b)
        (ATSPCore.Circuit.setupTicks n (ATSPCore.Circuit.pathWidth n b) + (k + 1) * ATSPCore.Circuit.pathFrame n b) +
      2 * (ATSPCore.Circuit.combinedWidth n b + 2) +
    ATSPCore.Circuit.unitCost (ATSPCore.Circuit.combinedWidth n b)
ATSPCore.Circuit.price_pair {V : Type} [Fintype V] (I : Type) [Fintype I] (P : ATSPCore.Parts V) (b : ℕ) :
  ∃ c,
    ∀ (k : ℕ),
      P.letters.card ≤ 2 ^ k →
        ∀ (N : ATSPCore.Network V I) (h : ATSPCore.Bounded N (2 ^ b)) (sq : P.R.card = P.U.card) (A : Finset I)
          (H : Finset V) (r : V → Option I) (t : V → V) (D : Finset (V × V)),
          ATSPCore.Circuit.Models
            (ATSPCore.Circuit.pairRun c k
              (ATSPCore.Chip.pins { N := N, P := P, A := A, locked := H, opt := r, tgt := t, square := sq, rate := h })
              (ATSPCore.Circuit.roadInput { N := N, pins := D, rate := h }))
            (ATSPCore.Word.combine (ATSPCore.Hungarian.solve P.R P.U (ATSPCore.edgeCost N P A H r t))
              (ATSPCore.Stream.pathCost N P D k))
            (ATSPCore.Circuit.pairTime (Fintype.card V) (Fintype.card I) b (ATSPCore.visits P k))
            (ATSPCore.Circuit.pairSpace (Fintype.card V) (Fintype.card I) b k)
structure ATSPCore.Chip.Branch (V I : Type) (b : ℕ) : Type
number of parameters: 3
fields:
  ATSPCore.Chip.Branch.N : ATSPCore.Network V I
  ATSPCore.Chip.Branch.P : ATSPCore.Parts V
  ATSPCore.Chip.Branch.A : Finset I
  ATSPCore.Chip.Branch.locked : Finset V
  ATSPCore.Chip.Branch.opt : V → Option I
  ATSPCore.Chip.Branch.tgt : V → V
  ATSPCore.Chip.Branch.square : self.P.R.card = self.P.U.card
  ATSPCore.Chip.Branch.rate : ATSPCore.Bounded self.N (2 ^ b)
constructor:
  ATSPCore.Chip.Branch.mk {V I : Type} {b : ℕ} (N : ATSPCore.Network V I) (P : ATSPCore.Parts V) (A : Finset I)
    (locked : Finset V) (opt : V → Option I) (tgt : V → V) (square : P.R.card = P.U.card)
    (rate : ATSPCore.Bounded N (2 ^ b)) : ATSPCore.Chip.Branch V I b
ATSPCore.Chip.reduce_correct {V : Type} [Fintype V] {w : ATSPCore.Hungarian.Table V} {R U : Finset V} {b : ℕ}
  (price : ATSPCore.Hungarian.Priced R U w (2 ^ b)) (sq : R.card = U.card) :
  ATSPCore.Chip.reduce w R (ATSPCore.Chip.finalState w R U b) = ATSPCore.Hungarian.solve R U w
ATSPCore.Chip.port_count {V : Type} {b : ℕ} {I : Type} [Fintype V] [Fintype I] :
  Fintype.card (ATSPCore.Chip.Port V I b) = ATSPCore.Chip.portCount (Fintype.card V) (Fintype.card I) b
def ATSPCore.Chip.width : ℕ → ℕ → ℕ :=
fun n b => b + n * (2 * (n + 1)) + 4
def ATSPCore.Chip.matchFee : ℕ → ℕ → ℕ → ℕ :=
fun n a b => ATSPCore.Chip.matchGates n a b + (ATSPCore.Chip.width n (b + 1) + 2)
ATSPCore.Chip.matching_resources (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :
  ∃ c,
    c.ops.length ≤ ATSPCore.Chip.matchGates (Fintype.card V) (Fintype.card I) b ∧
      ∀ (j : ATSPCore.Chip.Branch V I b),
        have t := ATSPCore.Chip.matchFee (Fintype.card V) (Fintype.card I) b;
        ATSPCore.Circuit.Models (ATSPCore.Circuit.fire c (ATSPCore.Chip.pins j)) (ATSPCore.Chip.optimum j) t t
ATSPCore.Circuit.reachBits {X V : Type} {G : ATSPCore.Circuit.Bank X} {t : ℕ} {U : X → Finset V} {p : X → V → Prop}
  {e : X → V → V → Prop} [Fintype V] (u : ∀ (i : V), ATSPCore.Circuit.Has G 1 fun x => i ∈ U x)
  (s : ∀ (i : V), ATSPCore.Circuit.Has G t fun x => p x i)
  (a : ∀ (i j : V), ATSPCore.Circuit.Has G 1 fun x => e x i j) :
  ATSPCore.Circuit.Makes G (ATSPCore.Circuit.floodFee (Fintype.card V) t)
    (ATSPCore.Circuit.mask fun x => ATSPCore.reach (U x) (p x) (e x))
structure ATSPCore.Guard.Guess (V I : Type) [Fintype V] [Fintype I] (L : ℕ) : Type
number of parameters: 5
fields:
  ATSPCore.Guard.Guess.P : ATSPCore.Parts V
  ATSPCore.Guard.Guess.A : Finset I
  ATSPCore.Guard.Guess.W : Finset (I × I)
  ATSPCore.Guard.Guess.B : Finset (V × V)
  ATSPCore.Guard.Guess.f : ATSPCore.Fixed V I
  ATSPCore.Guard.Guess.links : self.W ∈ ATSPCore.smallSets (I × I) (self.A.card - 1)
  ATSPCore.Guard.Guess.pins : self.B ∈ ATSPCore.smallSets (V × V) self.W.card
  ATSPCore.Guard.Guess.rows : self.f ∈ ATSPCore.settings V I (ATSPCore.fixBudget self.A self.W L)
constructor:
  ATSPCore.Guard.Guess.mk {V I : Type} [Fintype V] [Fintype I] {L : ℕ} (P : ATSPCore.Parts V) (A : Finset I)
    (W : Finset (I × I)) (B : Finset (V × V)) (f : ATSPCore.Fixed V I)
    (links : W ∈ ATSPCore.smallSets (I × I) (A.card - 1)) (pins : B ∈ ATSPCore.smallSets (V × V) W.card)
    (rows : f ∈ ATSPCore.settings V I (ATSPCore.fixBudget A W L)) : ATSPCore.Guard.Guess V I L
ATSPCore.Guard.guard_resources (V I : Type) [Fintype V] [Fintype I] (L : ℕ) :
  ∃ c,
    ∀ (d : ATSPCore.Guard.Guess V I L),
      have r := ATSPCore.Circuit.fire c (ATSPCore.Guard.input d);
      (r.value false = true ↔ ATSPCore.Stream.treeTest d.P d.A d.W d.B) ∧
        (r.value true = true ↔ ATSPCore.Stream.linkTest d.P d.A d.W d.B L d.f) ∧
          r.ticks ≤ ATSPCore.Guard.guardFee (Fintype.card V) (Fintype.card I) ∧
            r.peak ≤ ATSPCore.Guard.guardFee (Fintype.card V) (Fintype.card I)
'ATSPCore.Stable.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.splice_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.splice_decreases' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.splice' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.tour_iff_reaches' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tour.no_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.shifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.valid_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.total_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.lift_tour' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.exact_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Origin.unique' depends on axioms: [propext, Quot.sound]
'ATSPCore.Origin.source' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tour.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.crosses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.small_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.pinned_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.node_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.found' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.trace_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.obstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clean_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.search_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.canonical_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.recognition_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.success' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.count_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.factor_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.matching_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.certified_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.recognized_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.le_better' depends on axioms: [propext, Quot.sound]
'ATSPCore.Word.le_combine' depends on axioms: [propext, Quot.sound]
'ATSPCore.Word.le_best' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.run_append' depends on axioms: [propext, Quot.sound]
'ATSPCore.Word.order_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.single' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.half' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.calls_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.choose_mono_left' depends on axioms: [propext, Quot.sound]
'ATSPCore.binom_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.branch_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.depth_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.last_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.proportion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain90' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain75' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain747' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.overlay85' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.overlay94' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Parts.alphabet_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Parts.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Prefix.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.suffix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.physical_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.change' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.stop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Signal.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Signal.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.mem_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.mem_letters' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Matching.column' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cover_of_tour' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Arrives.along' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.forced_link' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.account' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.pin_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.pin_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.signal_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.join_bijections' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Matching.replace' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.origin_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.matching_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.joined_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.combine_components' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.split_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.Board.start' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.Board.rest' depends on axioms: [propext, Quot.sound]
'ATSPCore.Packing.Board.shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.Bij_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.drop_route' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.pop_route' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.grow_route' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.Paths.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.peel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.restore' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.finish' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.order_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.encode' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.decode' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.initial_board' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.paths_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.packed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.state_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.state_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.advance_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.run_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.solve_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Signal.copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Locks.apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.lock_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.edge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.matching_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.matching_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.hybrid_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.hybrid_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.recognized_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.image_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.size_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.sum_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.exact_cost' does not depend on any axioms
'ATSPCore.Hungarian.optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.seed_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.pick_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.raise_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.raise_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.patch_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.switch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.grow_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.augment_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.base_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.build_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.raise_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.augment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.build_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.union_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cuts_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cuts_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Parts.square' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.sequence_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.sequence_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.small_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.settings_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.guard_iff' depends on axioms: [propext, Quot.sound]
'ATSPCore.change_locks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.branch_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.solver_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.solver_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.solver_recognized' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Factors.represents' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.tour_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.minimum_of_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.solver_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.sum_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.small_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.small_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.candidate_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cut_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.visits_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.layer_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.ext_cost' depends on axioms: [propext]
'ATSPCore.Stream.choose_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.choose_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.nodes_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.subset_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.subsets_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.choices_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.flood_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.flood_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.reach_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.reach_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.reach_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.visible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.joins_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.best_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.best_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.word_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.visit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.link_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.tree_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.assign_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.small_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.price_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.optimize_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.overlay_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.plain_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.tally_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.repeat_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.batch_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.layer_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.extras_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.log_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.total_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.plain_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.overlay_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.best_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.charge_bound' depends on axioms: [propext, Quot.sound]
'ATSPCore.edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.run_bound' depends on axioms: [propext, Quot.sound]
'ATSPCore.word_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.packing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.assignment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.tour_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.choose_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.word_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.events_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.traversal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.overhead_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.cube_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.eventual_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.fixed_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.inflate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.power_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.call_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.reported_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clamp_walks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clamp_admits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clamped_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clamped_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.exits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.from_tour' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.close' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.path_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Answer.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.dispatch_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.factor_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.recover_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.scans_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.history_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.Within.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.scans_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.history_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.scan_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.edge_scans' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Gates.keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Gates.append' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.mono' does not depend on any axioms
'ATSPCore.Circuit.Makes.out' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.input' does not depend on any axioms
'ATSPCore.Circuit.Has.lit' does not depend on any axioms
'ATSPCore.Circuit.Has.mono' does not depend on any axioms
'ATSPCore.Circuit.Has.convert' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.Has.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.bin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.neg' does not depend on any axioms
'ATSPCore.Circuit.Makes.thenBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.make' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.anyOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.any' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.every' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_subdomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Clean.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.shrinking' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.shrink_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.witness_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.tail_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.carry_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.carry_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.sum_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.read_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.WordBits.inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.carry_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.WordBits.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.WordBits.negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.TableBits.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Inputs.high' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Inputs.low' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.member' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.selfMask' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.mask_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.erase_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Edges.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.walk_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.clean_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.prune_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.shrink_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.oracle_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Pin.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.registers' depends on axioms: [propext]
'ATSPCore.Circuit.present.push' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.compile_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.compile' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.loaded' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.mask_loaded' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.fields_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.compile_oracle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.issue_exact' depends on axioms: [propext]
'ATSPCore.Circuit.fire_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.marked_exact' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.scan_some' does not depend on any axioms
'ATSPCore.Circuit.scan_none' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.scan_bill' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.drop_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.population_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.check_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.node_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.node_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.traversal_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.emitted_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.traverse_found' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.traverse_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.capped_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.start_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.search_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.recognition_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.unpack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.after_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.safe_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.digit_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.signed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.packed_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Encoded.bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.less' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.prefer_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.min_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.sum_output' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.operand_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.build_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.scalar_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Models.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Models.pre' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.literal_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.missing_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Models.join' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Models.best' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.fold_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.select_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.select_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.event_pos' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.frame_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.frame_space' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.safe_of_abs' depends on axioms: [propext]
'ATSPCore.Circuit.child_sum_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.headroom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.state_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.path_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.path_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.winner' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Wins.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.elected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.vacant' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.dispatch_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.election' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.frozen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.finish' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.process_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.reduce_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.layout' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.get' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.active' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.col' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.left' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.result' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.alt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.p' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.q' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Data.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Data.read' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Small.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Small.next' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Small.slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Small.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.subtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.slackBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.compareBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.pivotBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.holderBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.mux' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.inserted' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Writes.save' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Writes.select' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.reset' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.dualP' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.dualQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.patched' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.changeState' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.ownerNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.stepNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.layers' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.rowNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.processNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.finalNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.digits' depends on axioms: [propext]
'ATSPCore.Chip.recordBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.collect' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.gather' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.gatherAll' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.readout' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.tableSolve' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.output_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.fit_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.rowPort' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.colPort' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.port_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.priceBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.cheaper' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.oneEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.quoteBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.pricedAll' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.valueGates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.matching_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.compose_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.roadValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.roadCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.transitionBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.table_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.build_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.path_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.extended' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.safe_larger' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Models.widened' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.total_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.combined' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.price_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.reachBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.setting_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.col' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.active' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.link' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.opt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.target' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.seedBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.sight' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.port' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.paid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.links' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.guard_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.ATSPCore.Splice 16
MathProofs.ATSPCore.Pins 24
MathProofs.ATSPCore.Search 34
MathProofs.ATSPCore.Walks 36
MathProofs.ATSPCore.Relaxation 42
MathProofs.ATSPCore.Recognition 13
MathProofs.ATSPCore.Certificates 12
MathProofs.ATSPCore.Physical 87
MathProofs.ATSPCore.Routing 53
MathProofs.ATSPCore.Witness 13
MathProofs.ATSPCore.Join 9
MathProofs.ATSPCore.Branches 18
MathProofs.ATSPCore.Locks 14
MathProofs.ATSPCore.Word 51
MathProofs.ATSPCore.Board 34
MathProofs.ATSPCore.Peel 4
MathProofs.ATSPCore.Packing 25
MathProofs.ATSPCore.Midpoint 37
MathProofs.ATSPCore.Machine 24
MathProofs.ATSPCore.Assignment 13
MathProofs.ATSPCore.Dual 98
MathProofs.ATSPCore.Slack 22
MathProofs.ATSPCore.Alternating 8
MathProofs.ATSPCore.Augment 38
MathProofs.ATSPCore.Guesses 47
MathProofs.ATSPCore.Streaming 69
MathProofs.ATSPCore.Flood 17
MathProofs.ATSPCore.Solver 23
MathProofs.ATSPCore.Optimum 9
MathProofs.ATSPCore.Evaluation 53
MathProofs.ATSPCore.Magnitude 13
MathProofs.ATSPCore.Enumeration 18
MathProofs.ATSPCore.Rates 20
MathProofs.ATSPCore.Work 18
MathProofs.ATSPCore.Accounting 30
MathProofs.ATSPCore.Totals 17
MathProofs.ATSPCore.Prices 16
MathProofs.ATSPCore.History 37
MathProofs.ATSPCore.Bits 9
MathProofs.ATSPCore.Gates 40
MathProofs.ATSPCore.Boolean 101
MathProofs.ATSPCore.Schedule 69
MathProofs.ATSPCore.Clamp 12
MathProofs.ATSPCore.Shrink 18
MathProofs.ATSPCore.Decision 21
MathProofs.ATSPCore.Greedy 7
MathProofs.ATSPCore.Arithmetic 33
MathProofs.ATSPCore.Tests 29
MathProofs.ATSPCore.Ports 47
MathProofs.ATSPCore.Controller 42
MathProofs.ATSPCore.Fallback 18
MathProofs.ATSPCore.Frames 43
MathProofs.ATSPCore.CallRates 26
MathProofs.ATSPCore.Dispatch 10
MathProofs.ATSPCore.RecognizeBits 21
MathProofs.ATSPCore.RecoveryCost 7
MathProofs.ATSPCore.Scalar 44
MathProofs.ATSPCore.Pivot 14
MathProofs.ATSPCore.MatchState 49
MathProofs.ATSPCore.MatchResult 9
MathProofs.ATSPCore.Register 29
MathProofs.ATSPCore.MatchWidth 7
MathProofs.ATSPCore.MatchCompare 11
MathProofs.ATSPCore.Switch 6
MathProofs.ATSPCore.Adjustment 35
MathProofs.ATSPCore.Rounds 17
MathProofs.ATSPCore.Rows 12
MathProofs.ATSPCore.Collect 16
MathProofs.ATSPCore.Unit 32
MathProofs.ATSPCore.Combine 30
MathProofs.ATSPCore.Selection 27
MathProofs.ATSPCore.WordFees 16
MathProofs.ATSPCore.MeteredWord 27
MathProofs.ATSPCore.PathBill 10
MathProofs.ATSPCore.MatchOutput 8
MathProofs.ATSPCore.BranchInput 59
MathProofs.ATSPCore.EdgeTests 8
MathProofs.ATSPCore.EdgeNet 15
MathProofs.ATSPCore.MatchBill 14
MathProofs.ATSPCore.RouteTable 43
MathProofs.ATSPCore.Transitions 12
MathProofs.ATSPCore.PathSetup 5
MathProofs.ATSPCore.Widen 22
MathProofs.ATSPCore.PricePair 27
MathProofs.ATSPCore.ReachBits 16
MathProofs.ATSPCore.GuardInput 53
MathProofs.ATSPCore.GuardReach 15
MathProofs.ATSPCore.GuardTests 19
MathProofs.ATSPCore 0
MODULES=89 DECLARATIONS=2372 THEOREMS=1345
AXIOMS=3 [Quot.sound, Classical.choice, propext] NONSTANDARD=0
```

## Original axiom output

```text
'AdditiveCoreTSP.diagonalBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdditiveCoreTSP.weightFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdditiveCoreTSP.exactBaseAtNinetyPercent' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdditiveCoreTSP.explicitModerateCoreBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.tiltFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.balanceIffMargins' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.twoTypesAtThreeQuarters' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.twoTypesAtNinetyPercent' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.eightTypesAtNinetyPercent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColorCoreSeams.pairCost_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColorCoreSeams.tripleCost_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.factorCost_witness' depends on axioms: [propext]
'CoreOneSidedHybrid.factorCost_lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.diagonalProductBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.ninetyPercentPreOverhead' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.seventyFivePercentPreOverhead' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.tiltedFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinplusDagCore.fixedShiftCounts' depends on axioms: [propext, Quot.sound]
'MinplusDagCore.depthOneCoreEightyFive' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinplusDagCore.depthOneCoreNinetyFour' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinplusDagCore.depthOneTilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'TypedCoreRecognition.directedTriangle' depends on axioms: [propext]
'TypedCoreRecognition.rectangle' depends on axioms: [propext]
'TypedCoreRecognition.incompatibleColumnForcesDeletion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColorCoreSeams.tailBoundary_cons' depends on axioms: [propext, Quot.sound]
'TypedCoreRecognition.branchesCover' depends on axioms: [propext, Classical.choice, Quot.sound]
AdditiveCoreTSP 11
BlockAdditiveCoreTSP 13
ColorCoreSeams 46
CoreOneSidedHybrid 6
MinplusDagCore 5
TypedCoreRecognition 4
MODULES=6 DECLARATIONS=85 THEOREMS=63
AXIOMS=3 [Quot.sound, Classical.choice, propext] NONSTANDARD=0
```

## Library kernel replay

```text
replaying MathProofs.ATSPCore
replaying MathProofs.ATSPCore.GuardTests
replaying MathProofs.ATSPCore.GuardReach
replaying MathProofs.ATSPCore.GuardInput
replaying MathProofs.ATSPCore.ReachBits
replaying MathProofs.ATSPCore.PricePair
replaying MathProofs.ATSPCore.Widen
replaying MathProofs.ATSPCore.PathSetup
replaying MathProofs.ATSPCore.Transitions
replaying MathProofs.ATSPCore.RouteTable
replaying MathProofs.ATSPCore.RecoveryCost
replaying MathProofs.ATSPCore.MatchBill
replaying MathProofs.ATSPCore.EdgeNet
replaying MathProofs.ATSPCore.EdgeTests
replaying MathProofs.ATSPCore.BranchInput
replaying MathProofs.ATSPCore.MatchOutput
replaying MathProofs.ATSPCore.Collect
replaying MathProofs.ATSPCore.Rows
replaying MathProofs.ATSPCore.Rounds
replaying MathProofs.ATSPCore.Adjustment
replaying MathProofs.ATSPCore.Switch
replaying MathProofs.ATSPCore.MatchCompare
replaying MathProofs.ATSPCore.MatchWidth
replaying MathProofs.ATSPCore.Register
replaying MathProofs.ATSPCore.MatchResult
replaying MathProofs.ATSPCore.MatchState
replaying MathProofs.ATSPCore.Pivot
replaying MathProofs.ATSPCore.PathBill
replaying MathProofs.ATSPCore.MeteredWord
replaying MathProofs.ATSPCore.WordFees
replaying MathProofs.ATSPCore.Selection
replaying MathProofs.ATSPCore.Combine
replaying MathProofs.ATSPCore.Unit
replaying MathProofs.ATSPCore.Scalar
replaying MathProofs.ATSPCore.RecognizeBits
replaying MathProofs.ATSPCore.Controller
replaying MathProofs.ATSPCore.Schedule
replaying MathProofs.ATSPCore.Ports
replaying MathProofs.ATSPCore.Boolean
replaying MathProofs.ATSPCore.Greedy
replaying MathProofs.ATSPCore.Decision
replaying MathProofs.ATSPCore.Tests
replaying MathProofs.ATSPCore.Arithmetic
replaying MathProofs.ATSPCore.Shrink
replaying MathProofs.ATSPCore.Gates
replaying MathProofs.ATSPCore.Bits
replaying MathProofs.ATSPCore.History
replaying MathProofs.ATSPCore.Dispatch
replaying MathProofs.ATSPCore.Fallback
replaying MathProofs.ATSPCore.Clamp
replaying MathProofs.ATSPCore.CallRates
replaying MathProofs.ATSPCore.Frames
replaying MathProofs.ATSPCore.Prices
replaying MathProofs.ATSPCore.Totals
replaying MathProofs.ATSPCore.Accounting
replaying MathProofs.ATSPCore.Evaluation
replaying MathProofs.ATSPCore.Flood
replaying MathProofs.ATSPCore.Streaming
replaying MathProofs.ATSPCore.Work
replaying MathProofs.ATSPCore.Optimum
replaying MathProofs.ATSPCore.Solver
replaying MathProofs.ATSPCore.Guesses
replaying MathProofs.ATSPCore.Magnitude
replaying MathProofs.ATSPCore.Augment
replaying MathProofs.ATSPCore.Alternating
replaying MathProofs.ATSPCore.Slack
replaying MathProofs.ATSPCore.Dual
replaying MathProofs.ATSPCore.Assignment
replaying MathProofs.ATSPCore.Locks
replaying MathProofs.ATSPCore.Machine
replaying MathProofs.ATSPCore.Packing
replaying MathProofs.ATSPCore.Peel
replaying MathProofs.ATSPCore.Board
replaying MathProofs.ATSPCore.Branches
replaying MathProofs.ATSPCore.Join
replaying MathProofs.ATSPCore.Witness
replaying MathProofs.ATSPCore.Routing
replaying MathProofs.ATSPCore.Physical
replaying MathProofs.ATSPCore.Rates
replaying MathProofs.ATSPCore.Enumeration
replaying MathProofs.ATSPCore.Midpoint
replaying MathProofs.ATSPCore.Word
replaying MathProofs.ATSPCore.Certificates
replaying MathProofs.ATSPCore.Recognition
replaying MathProofs.ATSPCore.Walks
replaying MathProofs.ATSPCore.Search
replaying MathProofs.ATSPCore.Pins
replaying MathProofs.ATSPCore.Relaxation
replaying MathProofs.ATSPCore.Splice
```

## Original kernel replay

```text
replaying TypedCoreRecognition
replaying MinplusDagCore
replaying CoreOneSidedHybrid
replaying ColorCoreSeams
replaying BlockAdditiveCoreTSP
replaying AdditiveCoreTSP
```
