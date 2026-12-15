# PR #181 · Exact polynomial-space directed TSP with a structured core

**PARTIAL.** The exact tour reductions, bounded-depth recognition search with supplied global factors, midpoint recursion and branch estimates are verified separately. The new proofs substantially extend the six original modules. The headline still needs a formal construction of the complete solver, including its polynomial-space implementation and its bit-time bound. The local build and manuscript checks do not by themselves qualify this PR for the unconditional merge bar.

[Paper](preprints/atsp-additive-core/paper.pdf) · [Source](preprints/atsp-additive-core/paper.tex) · [Proof map](lean/docs/atsp-additive-core.md) · [Library](lean/MathProofs/ATSPCore.lean) · [Audit](lean/ATSPCoreAudit.lean) · [Dossier](research/reports/2026-11-29-additive-core-tsp/README.md)

## Statements checked against the claim

The primary [factor report](research/reports/2026-11-29-additive-core-tsp/minplus-factor-core-tsp.md) has SHA-256 `7331e583979955b00b26c5abc3a1117f3a57a725153913ccb4d82d5c9f6e6259`. It asks for the optimum cost of a single Hamiltonian directed cycle in a complete loopless graph. All input weights are signed binary integers. Only internal arcs of the supplied core are constrained. The core has $p$ labels, the outside has $m$ and $n=p+m$. The factor width is $a$. Forbidden entries are allowed, with a finite attaining option on each physical arc. Any row and column shifts must also be applied to the crossing arcs. Neither unrestricted TSP nor general factor discovery is claimed.

For $n\ge 2$, $a\ge 1$ and $p\ge 2m$, the main target is deterministic time $\binom{p}{m}36^m 2^{O(\log^2(m+1))}(n+a+1)^{O(a)}\operatorname{poly}(N)$ and polynomial space in the input bit length $N$. The separate fixed-width $2^{O(m)}\operatorname{poly}(N)$ claim has no lower bound on the core fraction. In both cases the factor eligibility of a pair at a port must be the conjunction of row and column eligibility. Arbitrary independent prohibitions on individual pairs at the same port could invalidate the swap proof.

The [overlay report](research/reports/2026-11-29-additive-core-tsp/minplus-dag-core-tsp.md) permits an exceptional price on a supplied directed acyclic graph of depth $L$. Its SHA-256 is `f99dc91611a197752936050e976e3c659258ce40d07855952d9ab40d656b26f3`. The verification uses the equivalent walk condition that no walk of $L+1$ edges exists. Positive-length walks can repeat labels. A directed cycle would admit walks of arbitrary length. For a unit base with zero exceptional prices on a directed matching between disjoint sets, `matching_rank` gives a lower bound of one pure factor per matched pair. It assumes no direct option on the submatrix, zero matched prices and crossed prices at least one. The lower bound follows by adding the two crossed inequalities for a hypothetical shared factor.

### Original formal scope

The original modules establish diagonal and tilt estimates, selected strict rational comparisons, balance of typed margins, pair and triple costs at a concatenation, a shift count, triangle and rectangle identities, and local deletion arguments. In particular, `factorCost_witness` assumes an attaining factor at every position and chooses them simultaneously. `factorCost_lowerBound` assumes each available cost dominates the original charge. Neither concludes the existence of a connected optimum, a solver or a resource bound. The original files have no complete tour theorem.

### Exact mathematical reductions now in Lean

1. **Tour and assignment.** `Tour` is a permutation with only trivial invariant cuts. `tour_iff_reaches` proves the single-cycle condition. The off-diagonal minimum in `Network.represents` includes a lower bound for every available option as well as an attaining option. For a finite nontrivial vertex type and every integer $z$, `exact_relaxation` equates the existence of a tour costing at most $z$ with the existence of a connected assignment charged at most $z$. It permits nonminimizing port choices in the reverse direction. Switching the heads of two arcs at the same port preserves price and eligibility. Cutting across two cycles strictly reduces the number of invariant cuts. The resulting tour has no physical loop. `shifts` gives the constant price correction.
2. **Pinned links.** An assignment is covered if every label lies on a segment starting at a marked emitter. `small_witness` extracts at most $|A|-1$ directed links spanning the active ports $A$ of a marked tour. `pinned_connected` applies to *any* covered assignment with the same active set and witnessed links. It allows different physical choices on the remaining links. The coverage requirement rules out separate all-direct cycles. With $p>(L+1)m$, `count_direct` and `factor_exists` exclude a mark-free permutation. `certified_iff` proves exact threshold equivalence with the resulting existential certificate. In the plain case $L=0$ and the exceptional relation is empty.
3. **Recognition.** With factors supplied globally, a retained price above a feasible factor price forces an endpoint deletion. A price strictly below all available factor prices forces an overlay arc, including when no factor is available. `Network.admits_iff` proves these tests sufficient and necessary. `Network.failure` and `Network.success` certify failure or a returned core within budget. `search_size` bounds the number of recursive calls by $(m+1)(L+2)^m$. `recognized_iff` gives the tour equivalence on the original full matrix after a successful search, subject to the same core size condition. It does not optimize on the smaller retained matrix.
4. **Midpoint recursion.** `Word.correct` is a two-way comparison for arbitrary finite-state transitions with signed integer charges and forbidden steps. A run visits every letter exactly once between its two boundary states. Given $q\le 2^k$ it equates the returned threshold decision with literal run feasibility. `Word.calls_bound` proves $4^q(1+4R)^k$ for the full recursion count with $R$ states. This isolates the combinatorial recursion from the specific encoding of paths.
5. **Branch and rate calculations.** For each fixed pair of run counts $(d,s)$, `branch` equals $\binom p{d+s}\binom{d+s}d\binom md4^{m+s}$. `branch_tilt` gives the overlay estimate for positive rational $t$, $d+s\le h$, $d\le m$, $2h\le p$. `plain` gives $\binom pm36^m$ and `depth_one` gives $\binom p{2m}(14872/75)^m$. `proportion` transfers the rational comparisons to every larger core fraction. The 74.7% comparison missing from the original Lean file is now proved for the branch term, together with the other four rates.

| Case | Minimum core | Lean upper base on the branch term | Advertised time base with slack |
|---|---:|---:|---:|
| Plain | 90% | 1.959 | 1.960 |
| Plain | 75% | 3.950 | 3.951 |
| Plain | 74.7% | 3.995 | 3.998 |
| Depth one | 85% | 3.840 | 3.841 |
| Depth one | 94% | 1.967 | 1.968 |

These comparisons concern $d+s\le m$ in the plain case, and $d+s\le 2m$ and $d\le m$ at depth one. The plain advertised rates allow fixed $a$ or $a\log(n+1)=o(n)$. The depth-one claims use fixed $a$. The new formal estimates stop before the overhead in both cases. For the general overlay bound, $h=(L+1)m$ and $2h\le p$. The written argument allows any positive real tilt. The Lean bound uses positive rationals, including all advertised numerical choices. Extending the symbolic bound to real tilts remains a separate arithmetic step.

### Remaining proof obligations

- **From tours to physical branches and back.** Formalize the marked-run cut into disjoint $E,C,T$ with the bounds on $d,s$ and full-chain witnesses of length at most $L+1$. Prove the bijection between feasible pinned covers and accepted words, including reset ranks, the final sink, source and sink restrictions, each crossing charge and exceptional suffix. Construct the specific bounded-state transitions and prove their state count. The generic midpoint theorem takes those transitions as input.
- **Independent exact minimization.** Implement the assignment or circulation with mandatory throughput, missing factors, active ports, outside slots, distinct witnesses and pins. Prove that every pair of feasible component outputs covers every label exactly once, satisfies `Covered` and realizes every required `Link`, and that an optimizing tour supplies such components at its actual cost. Establish equality of the summed, independently minimized charges and the certificate minimum. The existential permutations in `Certified` give an exact criterion. Efficient enumeration of the certificates remains to be proved.
- **Resources.** Prove polynomial bit complexity and space for the signed matching solver and reconstruction of the relevant data. Formalize streaming of guesses, subset splits and child minima, with no stored exponential sets. Bound the number of branches, all work per node, recursion depth, live memory and cost bit lengths in a single algorithm. Derive the $(n+a+1)^{O(a(L+1))}$ factor, the $2^{O(\log^2(m+1))}$ plain overhead and the $2^{O(\log^2(n+1))}$ overlay overhead. Absorb them under the stated fixed-width or little-o growth assumptions. Cover the all-core, small-core fallback and empty-tour conventions. The per-branch inequalities alone do not certify these costs.
- **Outside parameter.** Prove the streamed perfect-color construction and cost, simultaneous selection of one boundary label per bucket, the middle assignments, profile convolutions, colored-word charges and connected stitching with the claimed fixed-width $2^{O(m)}\operatorname{poly}(N)$ time and polynomial space. The sharper splitter constants in the reports require a family with $e^{k+o(k)}\operatorname{poly}(N)$ members, polynomial delay and polynomial space. The targets before the $2^{o(m)}\operatorname{poly}(N)$ factor are $(16 e^2(2a+1)^2)^m$ for factors or one-sided types and $(16(3eab)^2)^m$ for rectangular types.
- **Recognition and typed variants.** Formalize a polynomial bit-cost implementation of the obstruction oracle, including clamping a binary depth limit, witness recovery, depth-first search and its additive composition with one full optimization. The abstract search theorem counts nodes. Separately, prove the missing-core one-sided recognizer, including the small-size potential fit, protected representative guesses, normalization at the two anchors, type-specific conflict branches, and the fixed-map triangle and rectangle sufficiency. Prove the $(a+1)^m n^{O(a)}\operatorname{poly}(N)$ search cost, the fixed-map $O^*(4^m)$ alternative and the corresponding composition bounds.
- **Restricted optimization.** The additive, rectangular and one-sided cover, matching, transport and color specializations remain written proofs. For $t\ge1$ the leading estimate to connect to those algorithms is $(2t+z)^{2m}(1+4/t^2)^p$ with $z=1,\sqrt{ab},a$ respectively, where $b$ is the column type count. Prove the profile cost $(n+1)^{O(ab)}$ or $(n+1)^{O(a^2)}$ in addition to the recursion overhead, and the rectangular streamed alternative with $2^{O(ab\log^2(n+1))}$ overhead and uniform polynomial space. At 90% core this includes the $1.85$ additive and $1.995$ eight-type time bases.

## Verification method

The submitted PR was `579e82f37d6b2d20c5caf16556eb92e91300eee9`. Merge `3fb701eceb5b788d47c797a884945b9e98ee49dc` first brought in master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through #180. During the shared build queue master advanced through #177 to `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`, integrated in `fbf9364f43d059064661d0d8e465fc6721832788`. All 31 research files were retained unchanged. No fetched scripts or Git hooks ran.

The preprint uses a square assignment after guessing port throughputs in place of the report's reservoir circulation. It describes a binary Toeplitz compression step for the elementary streamed coloring and switches successors to prove the tour reduction. These changes preserve the input promises. The separate code prototypes, the imported literature's performance claims and priority are outside the verification.

### Independent finite controls

A new small-instance implementation enumerated ordered cover words, port assignments and admissible subsets of pinned pairs. It retained only pin sets that certified connectivity for every compatible cover. Minimum costs matched full Hamiltonian permutation enumeration on 107 problems with two through seven vertices, two ports, forbidden entries, signed costs and large magnitudes. The sample had 61 plain, 34 depth-one and 12 depth-two cases. It examined 3,920 cover words and 116,511 assignment choices. The cut test rejected 23,828 disconnected combinations. These literal enumerations do not implement the claimed fast matching solver.

A separate check compared the global-factor deletion search with exhaustive subset enumeration and iterative source removal. All 2,376 decisions agreed, with 1,529 acceptances, 847 rejections and 9,337 search nodes. Exact rational comparisons passed for all five factor and overlay thresholds and 12 typed thresholds. These are finite controls only.

### Fresh Lean verification on bakkie

On 15 December 2026 the original six files were built from the tree at `142d9a3bd414e46401bb823cbb16422db4a45d49` (16:41:25 UTC to 16:42:03 UTC). The library and audit were built from `b370f8277eb667f2ebb7f5a908c67f2738f67ef6` (21:07:50 UTC to 21:08:08 UTC). The source trees of all six originals match the submission. The verification record is separate to avoid a self-referential commit ID.

- Elan used the repository pin `leanprover/lean4:v4.35.0`, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine dependency checkouts matched their manifest revisions with clean tracked files.
- Each fresh run used a Git archive and an initially empty output tree. The search path included that output tree and only the pinned dependency libraries. Each module built in dependency order using `lean -R . --trust=0 -DwarningAsError=true` and a new output path. All builds used `flock` on `/tmp/math-lean-build.lock` with a 100 GiB free-space check. Minimum available bytes were 1,643,562,749,952 for the originals, 1,639,163,936,768 for the new library and 1,643,565,314,048 for the PDF.
- All 20 changed Lean files, including the audit and umbrella, have zero whole-word matches for `sorry`, `admit` and `native_decide`. The umbrella and contents retain all prior lines, adding three and two lines respectively. Compilation covered the PR family. The unrelated umbrella imports were checked by diff.
- The negative control `leanchecker -v MathProofs.ATSPCore.Missing` failed as expected. Replay of `MathProofs.ATSPCore` matched both the source and build lists. The six original modules replayed separately. Named axiom prints cover every explicit theorem and lemma, including two extra prints in the original audit. Each audit checked the transitive axiom dependencies of every declaration in its modules, including generated names. Imported dependencies and audit drivers are excluded from the declaration counts.

| Scope | Modules | Named axiom prints | Declarations | Theorem declarations | Nonstandard axioms |
|---|---:|---:|---:|---:|---:|
| New library | 12 | 59 | 302 | 186 | 0 |
| Original modules | 6 | 26 | 85 | 63 | 0 |
| Combined | 18 | 85 | 387 | 249 | 0 |

The axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`.

### Manuscript

Two independent directories used Tectonic 0.17.0 in untrusted, cached-only mode with `SOURCE_DATE_EPOCH=1797292800`. Both renders passed `qpdf --check` and matched each other and the committed PDF byte for byte. All 15 fonts are embedded. The TeX logs have no missing characters, overfull boxes or unresolved references. The renderer emitted system Fontconfig configuration warnings. Visual inspection covered all ten pages.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 10 pages, 86,626 bytes | `da47d1c7cc98a9c8408cc47fe46d9add20eaf7809e80fc7c75b720b25545a4e6` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `53a9faf030ca488e1863273feeffbec1feb16083077a9d371a9e86d3db1bf7be` |

## New statements and axiom output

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
MathProofs.ATSPCore.Splice 16
MathProofs.ATSPCore.Pins 24
MathProofs.ATSPCore.Search 34
MathProofs.ATSPCore.Walks 36
MathProofs.ATSPCore.Relaxation 42
MathProofs.ATSPCore.Recognition 13
MathProofs.ATSPCore.Certificates 12
MathProofs.ATSPCore.Word 51
MathProofs.ATSPCore.Midpoint 37
MathProofs.ATSPCore.Enumeration 17
MathProofs.ATSPCore.Rates 20
MathProofs.ATSPCore 0
MODULES=12 DECLARATIONS=302 THEOREMS=186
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

## New kernel replay

```text
replaying MathProofs.ATSPCore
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
