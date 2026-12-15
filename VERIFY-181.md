# PR #181 · Exact polynomial-space directed TSP with a structured core

**PARTIAL.** Lean proves that the structured solver returns an attained optimum on the original directed tour problem. A one-path fallback covers small cores. Recognition with global factors, streaming of the main guesses, five rates for call counts and bit bounds during signed assignment are also proved. The advertised end-to-end bit-time and polynomial-space guarantees remain open in Lean, as do the separate coloring and typed algorithms. Keep the draft open.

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

### Remaining proof obligations

- **Main solver resources.** Prove a bit-level refinement of the finite-type, noncomputable Lean definitions. In particular, implement the comparisons, witness and minimum choices, bounded reachability and all finite-set operations on encoded data. Charge rejected guards, table scans, every generator and arithmetic operation, including all intermediate lengths and reconstruction of the data needed by the solver. Show that the sequential schedules, functions representing partial assignments, alternative matchings, continuations, indices and stacks together need only polynomially many live bits. Relate the separate counts to that implementation to prove the main and overlay time and space bounds in $N$. Neither a count of matching attempts and word calls nor an upper bound on the size of a slack accounts for those operations.
- **Outside parameter.** Prove the streamed perfect-color construction and cost, simultaneous selection of one boundary label per bucket, the middle assignments, profile convolutions, colored-word charges and connected stitching with the claimed fixed-width $2^{O(m)}\operatorname{poly}(N)$ time and polynomial space. The sharper splitter constants in the reports require a family with $e^{k+o(k)}\operatorname{poly}(N)$ members, polynomial delay and polynomial space. The targets before the $2^{o(m)}\operatorname{poly}(N)$ factor are $(16 e^2(2a+1)^2)^m$ for factors or one-sided types and $(16(3eab)^2)^m$ for rectangular types.
- **Recognition and typed variants.** Prove the bit and storage costs of the capped obstruction search, including witness recovery and depth-first evaluation, and the additive cost of composing it with one full optimization. Clamping, the node bound and the correctness of this composition are proved. Separately, prove the missing-core one-sided recognizer, including the small-size potential fit, protected representative guesses, normalization at the two anchors, type-specific conflict branches, and the fixed-map triangle and rectangle sufficiency. Prove the $(a+1)^m n^{O(a)}\operatorname{poly}(N)$ search cost, the fixed-map $O^*(4^m)$ alternative and the corresponding composition bounds.
- **Restricted optimization.** The additive, rectangular and one-sided cover, matching, transport and color specializations remain written proofs. For $t\ge1$ the leading estimate to connect to those algorithms is $(2t+z)^{2m}(1+4/t^2)^p$ with $z=1,\sqrt{ab},a$ respectively, where $b$ is the column type count. Prove the profile cost $(n+1)^{O(ab)}$ or $(n+1)^{O(a^2)}$ in addition to the recursion overhead, and the rectangular streamed alternative with $2^{O(ab\log^2(n+1))}$ overhead and uniform polynomial space. At 90% core this includes the $1.85$ additive and $1.995$ eight-type time bases.

## Verification method

The submitted PR was `579e82f37d6b2d20c5caf16556eb92e91300eee9`. Merge `3fb701eceb5b788d47c797a884945b9e98ee49dc` first brought in master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through #180. During the shared build queue master advanced through #177 to `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`, integrated in `fbf9364f43d059064661d0d8e465fc6721832788`. All 31 research files were retained unchanged. No fetched scripts or Git hooks ran.

The previous verification head was `31f914ba29fb993e4e8896ead25507088fba4dc3`. This tranche retained master through #172 (`066c1491d3c659b209224eda7c928ea11a091087`) and #140 (`d6621b1b7d4b7cec9604f5d27c483cf2ab87bdef`) in merges `703972926fa38d3f5e89202ff63b944f0b1af80b` and `aae66e36600f28cc4ea55479f23a22f3229f954f`. The revised manuscript uses the sparse row prescriptions and signed square assignment above. Literature performance claims, priority and the separate prototype programs are outside this audit.

### Independent finite controls

A separate implementation of the alternating-tree updates agreed with exhaustive permutation pricing on 19,893 square matrices. The test covered every matrix of dimensions zero through three with entries missing, $-1$ or $+1$, plus 25 seeded signed examples per dimension from four through eight with magnitudes up to $2^{95}$ and missing edges. It checked dual feasibility and tight alternative assignments at 83,499 steps, including 26,031 tree extensions and 4,081 empty cuts. These tests exercise a separate implementation.

In the previous tranche a small-instance implementation enumerated ordered cover words, port assignments and admissible subsets of pinned pairs. It retained only pin sets that certified connectivity for every compatible cover. Minimum costs matched full Hamiltonian permutation enumeration on 107 problems with two through seven vertices, two ports, forbidden entries, signed costs and large magnitudes. The sample had 61 plain, 34 depth-one and 12 depth-two cases. It examined 3,920 cover words and 116,511 assignment choices. The cut test rejected 23,828 disconnected combinations. These literal enumerations do not implement the claimed fast matching solver.

A separate check compared the global-factor deletion search with exhaustive subset enumeration and iterative source removal. All 2,376 decisions agreed, with 1,529 acceptances, 847 rejections and 9,337 search nodes. Exact rational comparisons passed for all five factor and overlay thresholds and 12 typed thresholds. These are finite controls only.

### Fresh Lean verification on bakkie

On 15 December 2026 both fresh runs used source commit `12b9ea1b4e3827ec5352b9262955c1365ae8ff48`. The library ran from 23:42:11 to 23:43:09 UTC and the originals from 23:43:09 to 23:43:41 UTC. The subsequent changes are the manuscript, documentation, contents listing and this record.

- Elan used the repository pin `leanprover/lean4:v4.35.0`, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine dependency checkouts matched their manifest revisions with clean tracked files.
- Each fresh run used a Git archive and an initially empty output tree. The search path included that output tree and only the pinned dependency libraries. Each module built in dependency order using `lean -R . --trust=0 -DwarningAsError=true` and a new output path. All builds used `flock` on `/tmp/math-lean-build.lock` with a 100 GiB free-space check. Minimum available bytes were 1,634,047,664,128 for the originals, 1,634,052,050,944 for the new library and 1,634,047,664,128 for the PDF.
- All 53 changed Lean files, including the audit and umbrella, have zero whole-word matches for `sorry`, `admit` and `native_decide`. The umbrella and contents retain all prior lines, adding three and two lines respectively. Compilation covered the PR family. The unrelated umbrella imports were checked by diff.
- The negative control `leanchecker -v MathProofs.ATSPCore.Missing` failed as expected. Replay of `MathProofs.ATSPCore` matched both the source and build lists. The six original modules replayed separately. Named axiom prints cover every explicit theorem and lemma, including two extra prints in the original audit. Each audit checked the transitive axiom dependencies of every declaration in its modules, including generated names. Imported dependencies and audit drivers are excluded from the declaration counts.

| Scope | Modules | Named axiom prints | Declarations | Theorem declarations | Nonstandard axioms |
|---|---:|---:|---:|---:|---:|
| Library with aggregate | 45 | 251 | 1,229 | 728 | 0 |
| Original modules | 6 | 26 | 85 | 63 | 0 |
| Combined | 51 | 277 | 1,314 | 791 | 0 |

The axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`.

### Manuscript

Two independent directories used Tectonic 0.17.0 in untrusted, cached-only mode with `SOURCE_DATE_EPOCH=1797292800`. Both renders passed `qpdf --check` and matched each other and the committed PDF byte for byte. All 15 fonts are embedded. The TeX logs have no missing characters, overfull boxes or unresolved references. The renderer emitted system Fontconfig configuration warnings. Visual inspection covered all ten pages.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 10 pages, 85,918 bytes | `da985d45f2393fb1994a0cf2fa015c0c00a1f827fb4cf81848b6b469cca74f05` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `a3807338c6b3d71e1e33e02fb506c39e0c41a4fe05f30d3bdeea6db40c3d00ff` |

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
MathProofs.ATSPCore.Slack 21
MathProofs.ATSPCore.Alternating 8
MathProofs.ATSPCore.Augment 38
MathProofs.ATSPCore.Guesses 47
MathProofs.ATSPCore.Streaming 69
MathProofs.ATSPCore.Flood 17
MathProofs.ATSPCore.Solver 23
MathProofs.ATSPCore.Optimum 9
MathProofs.ATSPCore.Evaluation 53
MathProofs.ATSPCore.Fallback 18
MathProofs.ATSPCore.Clamp 12
MathProofs.ATSPCore.Magnitude 13
MathProofs.ATSPCore.Enumeration 18
MathProofs.ATSPCore.Rates 20
MathProofs.ATSPCore.Work 18
MathProofs.ATSPCore.Accounting 30
MathProofs.ATSPCore.Totals 17
MathProofs.ATSPCore.Prices 16
MathProofs.ATSPCore.Frames 43
MathProofs.ATSPCore.CallRates 26
MathProofs.ATSPCore.Dispatch 10
MathProofs.ATSPCore.History 37
MathProofs.ATSPCore.Bits 9
MathProofs.ATSPCore 0
MODULES=45 DECLARATIONS=1229 THEOREMS=728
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
