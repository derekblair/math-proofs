# PR #191 · Hasse-treedepth hardness for counting linear extensions

**PARTIAL.** Lean proves the whole counting reduction behind the headline, for every finite graph and every number of colors $r\ge1$. A graph $G$ has an equitable $r$-coloring if and only if some prime $p$ in a polynomial window does not divide the number of linear extensions of an explicit poset $P_p$. Every $P_p$ has polynomial size and height at most $3r+9$. Its cover graph has treedepth at most $r\max(d,r-1)+2r+6$ when $G$ has treedepth at most $d$.

Lean now also proves two more parts. The first is the reduction of Fellows et al. from Multicolored Clique to Equitable Coloring, with treedepth at most $r+3$ and agreement with their version that allows at most $r$ colors. The second is the headline corollary relative to an abstract cost model, with FPT, FPT many-one reductions and FPT truth-table reductions defined there. The corollary takes two explicit hypotheses that Lean does not prove: the cited W[1]-hardness of Multicolored Clique, and the FPT running time of building the queries. No concrete machine model is shown to satisfy the cost-model laws. See [Remaining gaps](#remaining-gaps).

[Paper](preprints/hasse-treedepth-hardness/paper.pdf) · [TeX](preprints/hasse-treedepth-hardness/paper.tex) · [Lean proof map](lean/docs/hasse-treedepth.md) · [Theorem](lean/MathProofs/HasseTreedepth/Main.lean) · [Fellows et al.](lean/MathProofs/HasseTreedepth/FellowsReduction.lean) · [Corollary](lean/MathProofs/HasseTreedepth/Hardness.lean) · [Audit](lean/HasseTreedepthAudit.lean) · [Research note](research/reports/2026-11-29-hasse-treedepth-hardness/README.md)

## What the kernel checked

### Theorem 1.1: the counting reduction

```lean
HasseTreedepth.hasseTreedepth_reduction {V : Type u} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    [DecidableEq V] [DecidableRel G.Adj] (hr : 0 < r) {d : ℕ} (hd : TreedepthLE G.Adj d) :
    ((∃ c : V → Fin r, Equitable G c) ↔
        ∃ p : ℕ, p.Prime ∧ redBase G r < p ∧ p ≤ cutoff (redBase G r) ∧
          ¬ p ∣ extCount (redLt G r p) (univ : Finset (RedPoset G r p))) ∧
      redBase G r ≤ (Fintype.card V + r + 1) ^ 4 ∧
      ∀ p : ℕ, IsStrictOrder (RedPoset G r p) (redLt G r p) ∧
        TreedepthLE (HasseAdj (redLt G r p)) (r * max d (r - 1) + 2 * r + 6) ∧
        HeightLE (redLt G r p) (3 * r + 9) ∧
        Fintype.card (RedPoset G r p) ≤ (Fintype.card V + r + 2) ^ 4 * (p + 1)
```

The [audit](lean/HasseTreedepthAudit.lean) restates this type with `Equitable` and `cutoff` written out. It checks the definitions below by `Iff.rfl` or `rfl` and shows that an edgeless graph has treedepth at most one.

* **Colorings.** `Equitable G c` says that `c : V → Fin r` is proper for the Mathlib graph `G` and that any two color classes differ in size by at most one. All `r` classes count, including empty ones. Fellows et al. ask for at most `r` colors; on their instances the two notions agree, and Lean proves it (`Fellows.equitable_iff_equitableAtMost`, below). The hypotheses are only `0 < r` and a treedepth bound; there is no divisibility or size condition on `G`.
* **Linear extensions.** `extCount lt S` is the number of lists without repetition, with the elements of `S` as members, that never put `b` before `a` when `lt a b`. For a strict order these lists are exactly the linear extensions.
* **Treedepth.** `TreedepthLE adj d` asks for an `ElimForest`: parent pointers and depths with roots at depth one, every child one deeper than its parent and all depths at most `d`, such that the ends of every edge are ancestor and descendant. Depths strictly increase toward the leaves, so this is a rooted forest, and the definition is the usual closure definition of treedepth.
* **Cover graph and height.** `HasseAdj lt x y` says that one of `x`, `y` covers the other, where `x` is covered by `y` when `lt x y` and no `z` has `lt x z` and `lt z y`. `HeightLE lt h` bounds by `h` the size of every finite set of pairwise comparable elements.
* **The posets.** `RedPoset G r p` is the gadget of [Gadget.lean](lean/MathProofs/HasseTreedepth/Gadget.lean) on `G` plus a clique on `padCount n r < r` new vertices, with class size `padClass n r` and all ordered adjacent pairs as edges. `redLt` is the transitive closure of 25 generator types. They match the `Arc` constructors of the note's `TreedepthActualGadget.lean` one for one, and the leaf families have the note's sizes $p-1$, $p-s-1$, $p-2$ and $p-2$ from `TreedepthGadgetSize.lean`. The construction uses only `G`, `r` and `p`; no elimination forest enters it.
* **Quantifiers.** The structural bounds hold for every natural number `p`. The equivalence quantifies over primes in `(D, (32(D+1))^4]`, where `D = redBase G r` is the number of petals plus the numbers of vertices and edges of the padded graph plus the class size.

The proof is gap by gap: every linear extension is cut at the anchors, and modulo `p` only the petal placements that encode a balanced proper coloring survive. This gives `e(P_p) ≡ A_p · M (mod p)`, with `A_p` prime to `p` and `M` the number of extensions of the remaining petals summed over balanced proper colorings of the padded graph. A Chebyshev-type bound then finds a prime that does not divide `M` whenever `M > 0`. The [proof map](lean/docs/hasse-treedepth.md) lists the module for each step.

### The reduction of Fellows et al.

For a finite type `W` with a linear order, a graph `G : SimpleGraph W` with decidable adjacency, and a coloring `col : W → Fin k`, [FellowsReduction.lean](lean/MathProofs/HasseTreedepth/FellowsReduction.lean) proves:

```lean
HasseTreedepth.Fellows.multiClique_iff_equitable (hk : k ≠ 1) :
    MultiClique G col ↔ ∃ c : EVert G col → Fin (numColors k), Equitable (eqGraph G col) c
HasseTreedepth.Fellows.equitable_iff_equitableAtMost :
    (∃ c : EVert G col → Fin (numColors k), Equitable (eqGraph G col) c) ↔
      EquitableAtMost (eqGraph G col) (numColors k)
HasseTreedepth.Fellows.treedepthLE_eqGraph : TreedepthLE (eqGraph G col).Adj (numColors k + 3)
HasseTreedepth.Fellows.card_eVert_le :
    Fintype.card (EVert G col) ≤ 35 * (Fintype.card W + k + 1) ^ 11
```

Here `numColors k = 2k^3 + 4k^2` is the number of index combinations of the colors; the audit restates all four with this value written out.

* **The problems** ([ColoringProblems.lean](lean/MathProofs/HasseTreedepth/ColoringProblems.lean)). `MultiClique G col` asks for `x : Fin k → W` with `col (x i) = i` and `x i`, `x j` adjacent for `i ≠ j`. `NumberListColorable H L h` asks for a proper coloring with `f v ∈ L v` in which every color `c` has exactly `h c` vertices. `ListEquitable H L` asks for a proper list coloring whose classes, over all colors, differ by at most one. `EquitableAtMost H r` is the question of Fellows et al.: a proper coloring by `Fin r` in which any two colors that are used have classes differing by at most one. The audit checks `MultiClique` and `EquitableAtMost` by `Iff.rfl`.
* **The chain.** [SelectionGadget.lean](lean/MathProofs/HasseTreedepth/SelectionGadget.lean) builds the gadget trees of height two and proves that, with the helper targets, a coloring that meets all targets selects exactly one gadget per group (`numberList_iff`). It also proves that the gadget forest has treedepth at most three. [CliqueGadget.lean](lean/MathProofs/HasseTreedepth/CliqueGadget.lean) makes the darts of `G` the gadgets and adds channel colors, numbers and targets. It proves `multiClique_iff_numberList` for `k ≠ 1`. [ListEquitable.lean](lean/MathProofs/HasseTreedepth/ListEquitable.lean) pads to List Equitable Coloring (`numberList_iff_listEquitable`). It joins a clique on the colors (`listEquitable_iff_equitable`) and bounds the treedepth by the number of colors plus the treedepth of the forest (`treedepthLE_listJoin_pad`). The construction involves no choice: vertices are numbered by their rank in the linear order.
* **Departures from the paper.** The construction follows *Inform. Comput.* 209 (2011), §2.2, with five repairs, each documented in the module docs and in §6 of the paper:
  1. The gadgets of group `(a, b)` also serve the class `a` itself through `τ_a[a, b]` or `τ_a[b, a]`, which are not colors, and the paper counts `k Z0` grandchildren. Without them there are `(k − 1) Z0`, and the target of `σ'[a, b]` becomes `(M − 1) + (Z1 + 1) + (k − 1)(M − 1) Z0`.
  2. The paper's numbers `v[up] ∈ [n²+1, n²+n]` and `e[up] ∈ [2n²+1, 2n²+m]` exceed its example `Z0 = n³` when `n = 2`. Here vertices are numbered below `n`, edges below `n²`, and `Z0 = n²`.
  3. Instead of equal class and edge-set sizes from `k!` copies of `G`, the targets of each group use its own number of darts.
  4. For `k = 1` the output is empty while a clique needs a vertex, so the equivalence assumes `k ≠ 1`; the corollary handles `k ≤ 1` directly.
  5. The paper pads with isolated one-color vertices without fixing the class size. Here every class is padded to `|V|`, with one more vertex with an empty list when the targets do not sum to `|V|`. The padding step is then correct for every instance of Number List Coloring.

### The corollary

[Parameterized.lean](lean/MathProofs/HasseTreedepth/Parameterized.lean) and [Hardness.lean](lean/MathProofs/HasseTreedepth/Hardness.lean) prove:

```lean
HasseTreedepth.Param.fpt_of_w1 (M : CostModel) (W1 : ParamProblem → Prop)
    (hW1 : ∀ P, W1 P → Nonempty (FPTReduction M P mcc)) (hbuild : BuildsQueries M)
    (hcount : FPTComputable M posets fun P : Poset => P.code.count) :
    ∀ P, W1 P → FPT M P
```

`fpt_of_w1_td` is the same with `posetsTd`, whose parameter is the treedepth alone.

* **Cost models.** A `CostModel` has a predicate `Runs f t`, read as "`f` is computable within `t a` steps on input `a`". Its laws are fields of the structure, not axioms: larger time bounds, sequential composition with added times, pairing, constant-time projections and Boolean negation, mapping over a list in the sum of the times plus the length, disjunction of a list in linear time, and divisibility in time polynomial in the bit lengths. The audit builds the model with `Runs` always true to show that the laws are consistent; that model makes every problem FPT and is only a consistency check.
* **FPT.** `FPTBound P t` says `t x ≤ f (param x) * (size x + 1)^e` for some function `f` and exponent `e`. `FPT M P` asks for a Boolean decision procedure whose `Runs` time has an FPT bound; the audit checks this by `Iff.rfl`. An `FPTReduction` is a map computable in FPT time that preserves answers, with the parameter of the image bounded by a function of the parameter and its size FPT-bounded. A `TTReduction` asks FPT-many queries, computed in FPT time with bounded parameters and FPT-bounded sizes, and combines their answers by a function that runs in polynomial time. `FPTReduction.fpt` and `TTReduction.fpt` prove that FPT is closed under both.
* **The problems.** A `PosetCode` is a Boolean matrix on `Fin N`; `count`, `td` and `height` are its number of linear extensions, the least treedepth of its Hasse diagram and its height. A `Poset` is a code whose relation is a strict order. `posets` has size `N` and parameter `td + height`. `mcc` is Multicolored Clique on a Boolean adjacency matrix with `n` vertices and a class map to `Fin k`, with size `n + k` and parameter `k`. `divExt` asks whether `p` divides `count` for a pair `(P, p)`, with size `N + p` and parameter `td + height`.
* **The reduction.** For `k ≥ 2`, `mccQueries x` lists, for every prime `p` of the window of Theorem 1.1, the poset `P_p` built from the output graph of Fellows et al. with `r = 2k^3 + 4k^2` colors. For `k ≤ 1` it lists one trivial query or none. `mccQueries_correct` proves that `x` is a yes-instance if and only if some query has answer no. The parameters are at most `r·max(r+3, r−1) + 2r + 6 + 3r + 9`, the sizes at most `sizeQ (n + k)` and the number of queries at most `sizeP (n + k) + 1`, both polynomials. `divExt_fpt` turns the counting algorithm into an FPT algorithm for `divExt`. Here `mccReduction` is a `TTReduction M mcc divExt`.
* **The hypothesis on building.** `BuildsQueries M` says that some function `F`, computable in FPT time in `M`, returns for every instance a list of queries that matches `mccQueries x` entry by entry up to relabeling the elements of each poset (`QueryEquiv`). The relabeling is needed because `mccQueries` numbers the poset elements by a choice of equivalence with `Fin N`; the rest of the construction is choice-free.

## Remaining gaps

The headline of the note is: if counting linear extensions were fixed-parameter tractable in the treedepth of the cover graph, even together with the height, then FPT = W[1]. Given the theorems above, these inputs remain.

**G1. Hardness of Multicolored Clique (cited, explicit hypothesis `hW1`).** The source-problem gap of the previous record is now formalized except for this input. Fellows et al., [On the complexity of some colorful problems parameterized by treewidth](https://doi.org/10.1016/j.ic.2010.11.026), *Inform. Comput.* 209 (2011), §2.2, cite the W[1]-completeness of Multicolored Clique from Fellows, Hermelin, Rosamond and Vialette, [On the parameterized complexity of multiple-interval graph problems](https://doi.org/10.1016/j.tcs.2008.09.065), *Theoret. Comput. Sci.* 410 (2009), 53–61. The [author copy](https://sites.cs.ucsb.edu/~daniello/papers/EqColoring.pdf) of Fellows et al. lists that reference under the title "On the fixed-parameter intractability and tractability of multiple-interval graph properties", with the same journal, volume and pages. Lean has no definition of W[1]. In `fpt_of_w1` the class is the parameter `W1`, and `hW1` says that each of its problems has an FPT reduction to `mcc`. For `W1 = W[1]` this hypothesis is the cited theorem. Belmonte, Kim, Lampis, Mitsou and Otachi, [Grundy distinguishes treewidth from pathwidth](https://arxiv.org/abs/2008.07425), §1.1, remark that this reduction gives W[1]-hardness for tree-depth, "though the result is claimed only for treewidth". The treedepth bound `r + 3` is now proved in Lean.

**G2. Running time and machine model (explicit hypothesis `BuildsQueries`).** The complexity-class steps are now formalized relative to an abstract cost model, with two parts not proved:

* `BuildsQueries M`: the queries, that is the window of primes and each poset `P_p` on the output of Fellows et al., can be written down in FPT time. The construction is explicit, and its size, parameter and count bounds are proved, but no program for it is written or timed.
* The cost model: no concrete machine model (Turing or RAM) is shown to satisfy the laws of `CostModel`. The theorems hold in every model that does.

Outside the headline and not checked: the order-dimension corollary of the note through Joret et al., and the note's structural and residue replays, which were not run because they are fetched scripts.

## Provenance and integration

Incoming draft [#191](https://github.com/derekblair/math-proofs/pull/191) at `485de82d747b3485aa4777e4d701fa2de5404df8` adds one directory, [research/reports/2026-11-29-hasse-treedepth-hardness](research/reports/2026-11-29-hasse-treedepth-hardness/), with the note, 11 Lean files, `check.sh` and two Python replays. Merge `0599d5d5e911f7366550cd4fb8c2889a0c0f6922` first brought in master `b7622164213055638ac43ca57889c26d41ce7f3c` without conflicts. Master had not moved when this tranche was committed. That directory is unchanged, with tree `d20e748dd76bd7301377befc8ac4cd4d81b2d409` at the draft head and after this verification. The note records no checksums. Its Lean files are outside the Lake build and take Claims 14–15 of Eiben et al. as given. By the note's own account they are "supporting theorems, not a formal proof of the original band decomposition for every linear extension, its configuration residues, the query-prime existence or the W[1] class reduction".

The first verification tranche (`6906def0559f433c74765724caf017bac9b5a9b1`) added 17 modules for the counting reduction, the umbrella, one import in `lean/Mathproofs.lean`, the audit, the proof map, the paper and one entry in `CONTENTS.md`. This tranche adds seven modules under [lean/MathProofs/HasseTreedepth/](lean/MathProofs/HasseTreedepth/), imports `FellowsReduction` and `Hardness` in the umbrella, and extends the audit, the proof map, the paper and the `CONTENTS.md` entry.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `ColoringProblems` | 95 | 8 | 3 | Multicolored Clique, Number List Coloring, List Equitable Coloring, at most `r` colors |
| `SelectionGadget` | 639 | 98 | 80 | gadget trees, selection by the helper targets, treedepth three |
| `CliqueGadget` | 675 | 174 | 117 | Theorem 3 of Fellows et al.: channels, numbers, targets |
| `ListEquitable` | 493 | 108 | 78 | padding, the clique on the colors, treedepth (Theorem 4) |
| `FellowsReduction` | 157 | 29 | 23 | the composed reduction, at-most-`r` agreement, `r + 3`, size |
| `Parameterized` | 323 | 142 | 59 | cost models, FPT, many-one and truth-table reductions |
| `Hardness` | 663 | 178 | 103 | poset codes, the queries, `fpt_of_w1`, `fpt_of_w1_td` |

The construction of Fellows et al. was read from the author copy linked above, as a downloaded PDF converted to text locally. The prime-window lemmas are ported from the note's `TreedepthPrimeExistence.lean`, and the generators follow its `Arc` list. Everything else was written for this verification. Master entries and imports are unchanged.

## Fresh build, audit and replay

Verified on nibbles, 16 December 2026 UTC. The recorded run held an exclusive `flock` on `/tmp/math-lean-build.lock` from start to finish. Before each step it also waited for at least 8 GiB of available memory and 4 GiB of free swap. At 8 of the 27 checks one other Lean or Tectonic process was running; this session's documentation checks and paper builds ran alongside. At least 23.1 GB of memory was available at every check. The smallest free-space sample on the root filesystem was 324,847,386,624 bytes, above the 100 GiB floor. Build outputs went to session scratch. No fetched scripts or hooks ran; the note's `check.sh` and Python replays were not executed. Local verification was independent of GitHub Actions.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on nibbles. All nine of its dependency checkouts matched `lean/lake-manifest.json`. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run, with digest `4aa497c04cadf6856c122e8cff3fabe03946cadbb71108cacef609cdd77ae11d`, the same as in the first tranche.
2. Copied the 24 modules, the umbrella, the audit and the pin files into a fresh directory. Compiled from an empty output tree in import order, with only that tree added to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. All 25 module logs were empty. The slowest module, `Gadget`, took 2.95 s. The largest peak memory was 3,292,804 KB, for `Hardness`. Every copied input was compared byte for byte with the worktree after the run.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true HasseTreedepthAudit.lean`. Build and audit passed from 14:38:39 to 14:40:00 UTC. Of the 32 explicit `#print axioms` queries, 31 returned exactly `[propext, Classical.choice, Quot.sound]` and `gen_of_covers` uses no axioms. The audit also runs `collectAxioms` on every declaration of the 25 modules, private ones included, and rejects any axiom outside this list.
4. Ran `leanchecker --fresh -v MathProofs.HasseTreedepth`. It imports the umbrella and replays every constant of its import closure, Mathlib included, into an empty kernel environment. The replay passed at 14:44:03 UTC with exit 0, after 4 minutes 3 seconds, with peak resident memory 3,302,560 KB. A replay of the nonexistent module `MathProofs.HasseTreedepth.Missing` was refused with exit 1. The first tranche's replay took 18 minutes 41 seconds while another lane compiled continuously; during this one no other Lean process was running.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| Counting reduction, with the umbrella | 18 | 1,366 | 1,088 |
| Fellows et al. and the corollary | 7 | 737 | 463 |
| `HasseTreedepth` in all | 25 | 2,103 | 1,551 |

```text
modules=25 declarations=2103 theorems=1551 axioms=#[propext, Classical.choice, Quot.sound]
```

The 24 modules, the umbrella and the audit (8,091 lines) contain no `sorry`, `admit`, `native_decide`, `unsafe` or custom `axiom`. No new declaration name in the `HasseTreedepth`, `Fellows`, `Selection` or `Param` namespaces repeats a root-level name. The verification changes pass `git diff --check`.

A first run of the same script was stopped during its replay because three module docs were corrected afterwards; its build and audit had passed. Only the recorded run's results are reported above.

## Paper

[Reproduction instructions](preprints/hasse-treedepth-hardness/README.md) give the Tectonic build. The source is LaTeX and uses only packages in Tectonic's cached bundle, so the build needs no network. Two fresh builds with Tectonic 0.17.0, `--only-cached --untrusted`, `SOURCE_DATE_EPOCH=1797379200` and an empty fontconfig file produced identical eight-page PDFs, also identical to the committed file. As in the first tranche, these light builds used the recipe's `LOCK` parameter with a private lock file. Poppler parsed the PDF 1.5 file and rendered all eight pages without errors. All 20 fonts are embedded Type 1C subsets. Tectonic reported no warnings, and no overfull or underfull boxes. All eight rendered pages were inspected.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-treedepth-hardness/paper.tex) | `1077c86db515a4fdc23afb1b364e57d42204e3f7ee5e953568b2abc3a0ddd4cc` |
| [paper.pdf](preprints/hasse-treedepth-hardness/paper.pdf) | `58d55f64a836352d859d3f8d8dfcd0dc370ddd73396a7203bfbf2e09dd8ae3d9` |

## Scope

The theorem is the full counting reduction for every finite simple graph and every `r ≥ 1`; it does not assume that `r` divides the number of vertices. Its height bound `3r + 9` improves the note's `3r + 11`. The treedepth bound equals the note's `2r + 6 + r·d'` with `d' = max(d, r − 1)`, the treedepth after padding. The reduction is a Turing reduction with polynomially many queries and is not parsimonious.

The corollary is stated for the uniform notion of fixed-parameter tractability: the functions `f` in the time bounds and the parameter bounds of reductions are arbitrary, and Lean does not track whether they are computable. Its conclusion for `W1 = W[1]` is the inclusion of W[1] in FPT, the nontrivial half of FPT = W[1]. No claim is made about #W[1]-hardness, feedback vertex set, or treedepth of the comparability graph.
