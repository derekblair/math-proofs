# PR #180 · Exact min-plus formula complexity of directed TSP

**PASS · merge-ready under the verified Lean and PDF criterion.** The matching upper and lower bounds and the squared-logarithm correction are unconditional for the stated formula model. No combinatorial, analytic or algorithmic hypothesis remains to discharge.

[Paper](preprints/tropical-tsp-formula/paper.pdf) · [Source](preprints/tropical-tsp-formula/paper.tex) · [Proof map](lean/docs/tropical-tsp-formula.md) · [Library](lean/MathProofs/TropicalTSP.lean) · [Audit](lean/TropicalTSPAudit.lean) · [Original claim](research/reports/2026-11-29-tropical-tsp-formula/tropical-tsp-formula.md)

## What changed

The submitted head `66cf4e744b7ab6399d43ed55d442c04730515187` had a written argument, a finite replay and six local Lean results. Those identities alone left the support extraction, completion bound, tree induction, attaining construction and asymptotic theorem open in Lean. It also lacked a mirrored preprint. Merge `b2cf09f18976051ff7586f1c64d9fa859e048cb3` brought in master `4878de56ffe45e21be6515e31cc0b6d5fdceb5c4` through #178 before the proof work. The four files in the original research directory remain byte-identical. The SHA-256 of the original mathematical statement is `d23d93ce26eaa4217d3e21719f81eef0f3feb430e8fd3a564fdcec8f27613ef8`.

The new Lean family and audit were checked from an archive of `7fec71b429680f95e963863eb4fece6c675230d7`. The paper, proof map and contents entry are at `95f516499b9550034d5b422bfaacfd1d263984a8`. The latter commit leaves the verified Lean files unchanged. The receipt is separate to avoid a self-referential commit ID. Relative to master, the umbrella gained three lines and the contents gained two. Neither lost any lines.

## Claim and hypothesis check

| Claim | What the kernel-checked statements give |
|---|---|
| Route problem | `TSP.cycle` takes any anchor in a finite vertex type of size at least two. `TSP.path` takes any two distinct endpoints. `routes` uses permutations of every remaining vertex, a starting arc and a final arc to the prescribed end. Tours are anchored at the same start and end. The degree is $d=|V|$ for tours and $d=|V|-1$ for paths. |
| Fixed formulas | A `Tree` is built only from loopless directed arc variables, arbitrary real constants, binary ordinary addition and binary minimum. Evaluation at each weight vector uses this same tree. Independent copies of a repeated subtree are charged separately. `Optimal` requires both attainment by an actual route and comparison with every route. |
| Exact size | $J(d,p)=p\binom{d-1}{p}$ and $H(1)=1$. For $d>1$, `H_split` and `H_le` give equality to the minimum of $J(d,p)(H(p)+H(d-p))$ over all proper positive splits. The `size` field of `Exact` realizes $H(d)$ variable occurrences and $H(d)-1$ binary gates in a single constant-free tree for all real inputs. `minimal` proves both lower bounds. The real-valued optimum is identified with a natural count by the witness. |
| Nonnegative prices | `Prices` requires exactly $a,b,c\ge0$, for variables, additions and minima respectively. Constants are free. `K_one`, `split_eq` and `split_le` express $K(1)=a+c$ and $K(d)=\min_p J(d,p)(K(p)+K(d-p)+b-c)$. `Exact.attain` and `Exact.bound` give optimum $K(d)-c$ including zero prices and $b<c$. The tree may depend on the prices. |
| Restricted domains | The hypothesis `Correct` on a competing tree is a disjunction. Any one of correctness on all real inputs, correctness on off-diagonal $\{0,1,2\}$, or correctness on directed metrics with off-diagonal $\{2,3,4\}$ suffices. `metric_weights` proves positivity and all triangles after setting the unused diagonal to zero. `test_domain` transfers the metric tests using diagonal invariance and the all-real witness. |
| Growth | With $L=\log_2 d$, `log_bound` gives $|\log_2 H(d)-2d-L^2/4|\le 4L+129$ for $d>0$. `growth` gives the multiplicative expression $4^d 2^{L^2/4+O(\log d)}$ with an actual Big O witness. `no_subfour` rules out any fixed multiple of $b^d$ for $0\le b<4$ eventually. Its premise `Exact P d` is supplied by the cycle and path theorems. |

### Proof differences and scope

The library retains all branches minimizing at the uniform middle weight. Testing the two uniform extremes fixes the degree. Two tests that distinguish a proposed support from its complement give equality with the route family. This avoids any assumption of homogeneity at the input or an extra operation for shifting weights.

For a fixed complementary multiset and $r$ missing arcs, the reverse list of missing destinations has a forced first element. Decoding proves injectivity into permutations of the other $r-1$ elements. The density induction needs only an upper bound on the size of a Cartesian image. A single polynomial inequality handles both signs of the shift. The construction sums independently chosen subpaths and takes a binary minimum over pivot choices. For the growth bound, the consecutive ratios of $J(d,p)/4^p$ reduce the uniform estimate to the endpoints. Explicit dyadic inequalities for fourth powers yield the asymptotic with the claimed coefficient.

The conclusions concern fixed binary formulas without sharing. They make no claim about symmetric TSP, arbitrary RAM or polynomial-space algorithms, shared circuits, adaptive branching, implementation time or priority. The supplied comparisons to other algorithms are outside this verification.

## Verification on bakkie

The clean run lasted from 14:46:10 to 14:46:47 UTC on 15 December 2026. All builds were serialized by `flock` on `/tmp/math-lean-build.lock` and gated on at least 100 GiB free. Minimum available space was 1,646,525,403,136 bytes during the clean Lean run and 1,646,521,196,544 bytes for the final two renders.

- Lean via elan at `leanprover/lean4:v4.35.0`, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib was `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine precompiled dependency checkouts matched the pinned revisions with clean tracked files.
- A fresh archive and empty local output tree were used. `LEAN_PATH` contained that tree and only the pinned dependency libraries. Each component was built in dependency order with `lean -R . --trust=0 -DwarningAsError=true` and a fresh output path. The aggregate, separate audit and original standalone module all passed. The repository-wide umbrella was checked for import preservation and tokens. The build scope was the PR family.
- Zero whole-word matches for `sorry`, `admit` or `native_decide` across all 17 changed Lean files, including the umbrella, audit and research source. No fetched scripts or Git hooks were run.
- `leanchecker -v MathProofs.TropicalTSP.Missing` failed as expected. `leanchecker -v MathProofs.TropicalTSP` exited zero. Its 14 replayed names matched the source and build lists exactly. The original `TropicalTSPFormula` also replayed independently.
- The named prints cover every explicit theorem and lemma. The module audit visits all compiled declarations, including generated names, and rejects any axiom outside the three listed below. The original standalone module was checked separately with the same traversal restricted to its own name. The audit drivers and imported dependencies are excluded from the counts.

| Scope | Modules | Named axiom prints | Declarations | Theorem declarations | Nonstandard axioms |
|---|---:|---:|---:|---:|---:|
| New library | 14 | 97 | 409 | 288 | 0 |
| Original standalone | 1 | 6 | 17 | 17 | 0 |
| Combined | 15 | 103 | 426 | 305 | 0 |

The union is exactly `propext`, `Classical.choice`, `Quot.sound`.

### Independent finite controls

A separate local implementation built 84 binary trees on two through seven vertices, with both route types and seven price vectors. It checked the actual tree costs and compared 21,672 evaluations with direct permutation minima. The inputs comprised 1,476 ternary and 1,476 metric instances covering every assignment on two and three vertices, plus 144 signed integer instances. Across 1,027 routes it grouped all proper arc subsets into 46,916 contexts and checked their completion bounds. It checked 65,536 uniform split estimates through $d=512$ and the balanced upper bound for each such size. The first six values were $1,2,6,21,88,360$. These controls are independent of the proofs.

### Manuscript

Both renders used separate directories, Tectonic 0.17.0, cached resources, untrusted mode and `SOURCE_DATE_EPOCH=1797292800`. They matched each other and the committed PDF byte for byte. Both passed `qpdf --check`. All 17 fonts are embedded. Tectonic emitted system Fontconfig configuration warnings. The TeX logs had no missing glyphs, overfull boxes or unresolved references. All six pages were visually inspected.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/tropical-tsp-formula/paper.pdf), 6 pages, 72,885 bytes | `9cd6f82397eb5ecbc9fe5ccfa12143eec5714366425e15160ba8daf3dbb49e04` |
| [paper.tex](preprints/tropical-tsp-formula/paper.tex) | `1e6db79e65c536a753db13d1ab0255d6617b3d83c3ae7f37383a843dbdb22182` |

## Elaborated statements and axiom output

```text
TSP.cycle {V : Type} [Fintype V] (s : V) (hd : 2 ≤ Fintype.card V) : TSP.Exact (TSP.tours s) (Fintype.card V)
TSP.path {V : Type} [Fintype V] (s t : V) (h : s ≠ t) : TSP.Exact (TSP.paths s t) (Fintype.card V - 1)
structure TSP.Exact {V : Type} (P : TSP.Family V) (d : ℕ) : Prop
number of parameters: 3
fields:
  TSP.Exact.attain : ∀ (r : TSP.Prices), ∃ f, f.Pure ∧ f.Solves P ∧ TSP.Tree.cost r f = TSP.K r d - r.c
  TSP.Exact.bound : ∀ (r : TSP.Prices) (f : TSP.Tree V), TSP.Correct P f → TSP.K r d - r.c ≤ TSP.Tree.cost r f
  TSP.Exact.size : ∃ f, f.Pure ∧ f.Solves P ∧ ↑f.leaves = TSP.H d ∧ ↑f.gates = TSP.H d - 1
  TSP.Exact.minimal : ∀ (f : TSP.Tree V), TSP.Correct P f → TSP.H d ≤ ↑f.leaves ∧ TSP.H d - 1 ≤ ↑f.gates
constructor:
  TSP.Exact.mk {V : Type} {P : TSP.Family V} {d : ℕ}
    (attain : ∀ (r : TSP.Prices), ∃ f, f.Pure ∧ f.Solves P ∧ TSP.Tree.cost r f = TSP.K r d - r.c)
    (bound : ∀ (r : TSP.Prices) (f : TSP.Tree V), TSP.Correct P f → TSP.K r d - r.c ≤ TSP.Tree.cost r f)
    (size : ∃ f, f.Pure ∧ f.Solves P ∧ ↑f.leaves = TSP.H d ∧ ↑f.gates = TSP.H d - 1)
    (minimal : ∀ (f : TSP.Tree V), TSP.Correct P f → TSP.H d ≤ ↑f.leaves ∧ TSP.H d - 1 ≤ ↑f.gates) : TSP.Exact P d
def TSP.Correct : {V : Type} → TSP.Family V → TSP.Tree V → Prop :=
fun {V} P f =>
  f.Solves P ∨
    TSP.Tree.Tests 0 f P ∨
      ∀ (w : TSP.Weight V), TSP.Tree.Triple 2 w → TSP.DirectedMetric w → TSP.Optimal P w (TSP.Tree.eval w f)
def TSP.DirectedMetric : {V : Type} → TSP.Weight V → Prop :=
fun {V} w =>
  (∀ (i : V), w (i, i) = 0) ∧ (∀ (i j : V), i ≠ j → 0 < w (i, j)) ∧ ∀ (i j k : V), w (i, k) ≤ w (i, j) + w (j, k)
TSP.growth :
  ∃ E, (E =O[Filter.atTop] fun d => Real.logb 2 ↑d) ∧ ∀ (d : ℕ), TSP.H d = 4 ^ d * 2 ^ (Real.logb 2 ↑d ^ 2 / 4 + E d)
TSP.log_bound {d : ℕ} (hd : 0 < d) : |TSP.errorTerm d| ≤ 4 * Real.logb 2 ↑d + 129
TSP.no_subfour (C b : ℝ) (hb : 0 ≤ b) (hlt : b < 4) :
  ∀ᶠ (d : ℕ) in Filter.atTop,
    ∀ (V : Type) (P : TSP.Family V), TSP.Exact P d → ∀ (f : TSP.Tree V), TSP.Correct P f → C * b ^ d < ↑f.leaves
'TSP.value_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.value_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.mem_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.join_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.cost_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.gate_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.active' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.uniform_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.expose_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.expose_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.pivotChoices' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.inverseDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.J_pos' depends on axioms: [propext, Quot.sound]
'TSP.eligible' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.K_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.split_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.split_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.K_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.K_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.H_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.H_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.H_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.leaf_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.fac_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Mass.inc' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Mass.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Mass.union' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.weighted_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Mass.product' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.subtree' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.order_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.order_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.order_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.orders_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.walk_append' depends on axioms: [propext]
'TSP.tails' depends on axioms: [propext]
'TSP.heads' depends on axioms: [propext]
'TSP.distinct_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.distinct_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.mem_routes' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.routes_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.read_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.decode' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.routes_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.code_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.code_bag' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.same_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.tail_perm' depends on axioms: [propext]
'TSP.eq_of_head_tail' depends on axioms: [propext]
'TSP.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.cuts_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.rest_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.route_sum' depends on axioms: [propext, Quot.sound]
'TSP.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Realizes.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Realizes.union' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.alternatives' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.construct' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.metric_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.Tree.diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.test_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.exact_routes' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.path' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.central_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.central_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.J_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.last_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.J_step' depends on axioms: [propext]
'TSP.rising' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.falling' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.J_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.H_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.H_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.J_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.smaller_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.large_child' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.balanced_child' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.exponential' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.dyadic_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.dyadic_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.log_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.eventually_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSP.no_subfour' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.TropicalTSP.Formula 137
MathProofs.TropicalTSP.Recurrence 51
MathProofs.TropicalTSP.Extract 22
MathProofs.TropicalTSP.Density 22
MathProofs.TropicalTSP.Routes 37
MathProofs.TropicalTSP.Capacity 9
MathProofs.TropicalTSP.Split 27
MathProofs.TropicalTSP.Construct 11
MathProofs.TropicalTSP.Exact 25
MathProofs.TropicalTSP.Binomial 28
MathProofs.TropicalTSP.Children 19
MathProofs.TropicalTSP.Dyadic 13
MathProofs.TropicalTSP.Growth 7
MathProofs.TropicalTSP 1
MODULES=14 DECLARATIONS=409 THEOREMS=288
AXIOMS=3 [Quot.sound, Classical.choice, propext] NONSTANDARD=0
'TropicalTSPFormula.pivotChoices' depends on axioms: [propext, Classical.choice, Quot.sound]
'TropicalTSPFormula.inverseDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
'TropicalTSPFormula.densityProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'TropicalTSPFormula.centralRatios' depends on axioms: [propext, Classical.choice, Quot.sound]
'TropicalTSPFormula.absoluteBaseFactor' depends on axioms: [propext]
'TropicalTSPFormula.weightedNegativeOffset' depends on axioms: [propext, Classical.choice, Quot.sound]
TropicalTSPFormula 17
MODULES=1 DECLARATIONS=17 THEOREMS=17
AXIOMS=3 [Quot.sound, Classical.choice, propext] NONSTANDARD=0
```
