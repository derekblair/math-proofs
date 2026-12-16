# PR #191 · Hasse-treedepth hardness for counting linear extensions

**PARTIAL.** Lean now proves the whole counting reduction behind the headline, for every finite graph and every number of colors $r\ge1$. A graph $G$ has an equitable $r$-coloring if and only if some prime $p$ in a polynomial window does not divide the number of linear extensions of an explicit poset $P_p$. Every $P_p$ has polynomial size and height at most $3r+9$. Its cover graph has treedepth at most $r\max(d,r-1)+2r+6$ when $G$ has treedepth at most $d$. Two inputs of the complexity headline remain outside Lean: the W[1]-hardness of Equitable Coloring for treedepth plus the number of colors (G1), and the parameterized-complexity definitions and running times (G2). See [Remaining gaps](#remaining-gaps). The incoming draft's black-box use of Claims 14–15 of Eiben et al. is no longer needed.

[Paper](preprints/hasse-treedepth-hardness/paper.pdf) · [TeX](preprints/hasse-treedepth-hardness/paper.tex) · [Lean proof map](lean/docs/hasse-treedepth.md) · [Theorem](lean/MathProofs/HasseTreedepth/Main.lean) · [Audit](lean/HasseTreedepthAudit.lean) · [Research note](research/reports/2026-11-29-hasse-treedepth-hardness/README.md)

## What the kernel checked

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

* **Colorings.** `Equitable G c` says that `c : V → Fin r` is proper for the Mathlib graph `G` and that any two color classes differ in size by at most one. All `r` classes count, including empty ones. Fellows et al. ask for at most `r` colors; on their instances the two notions agree (see G1). The hypotheses are only `0 < r` and a treedepth bound; there is no divisibility or size condition on `G`.
* **Linear extensions.** `extCount lt S` is the number of lists without repetition, with the elements of `S` as members, that never put `b` before `a` when `lt a b`. For a strict order these lists are exactly the linear extensions.
* **Treedepth.** `TreedepthLE adj d` asks for an `ElimForest`: parent pointers and depths with roots at depth one, every child one deeper than its parent and all depths at most `d`, such that the ends of every edge are ancestor and descendant. Depths strictly increase toward the leaves, so this is a rooted forest, and the definition is the usual closure definition of treedepth.
* **Cover graph and height.** `HasseAdj lt x y` says that one of `x`, `y` covers the other, where `x` is covered by `y` when `lt x y` and no `z` has `lt x z` and `lt z y`. `HeightLE lt h` bounds by `h` the size of every finite set of pairwise comparable elements.
* **The posets.** `RedPoset G r p` is the gadget of [Gadget.lean](lean/MathProofs/HasseTreedepth/Gadget.lean) on `G` plus a clique on `padCount n r < r` new vertices, with class size `padClass n r` and all ordered adjacent pairs as edges. `redLt` is the transitive closure of 25 generator types. They match the `Arc` constructors of the note's `TreedepthActualGadget.lean` one for one, and the leaf families have the note's sizes $p-1$, $p-s-1$, $p-2$ and $p-2$ from `TreedepthGadgetSize.lean`. The construction uses only `G`, `r` and `p`; no elimination forest enters it.
* **Quantifiers.** The structural bounds hold for every natural number `p`. The equivalence quantifies over primes in `(D, (32(D+1))^4]`, where `D = redBase G r` is the number of petals plus the numbers of vertices and edges of the padded graph plus the class size.

The proof is gap by gap: every linear extension is cut at the anchors, and modulo `p` only the petal placements that encode a balanced proper coloring survive. This gives `e(P_p) ≡ A_p · M (mod p)`, with `A_p` prime to `p` and `M` the number of extensions of the remaining petals summed over balanced proper colorings of the padded graph. A Chebyshev-type bound then finds a prime that does not divide `M` whenever `M > 0`. The [proof map](lean/docs/hasse-treedepth.md) lists the module for each step.

## Remaining gaps

The headline of the note is: if counting linear extensions were fixed-parameter tractable in the treedepth of the cover graph, even together with the height, then FPT = W[1]. Given the theorem above, two inputs remain.

**G1. Hardness of the source problem (cited, not formalized).** The reduction needs Equitable Coloring to be W[1]-hard parameterized by treedepth plus the number of colors. Fellows et al., [On the complexity of some colorful problems parameterized by treewidth](https://doi.org/10.1016/j.ic.2010.11.026), *Inform. Comput.* 209 (2011), §2.2, state W[1]-hardness for treewidth plus the number of colors. Reading their construction ([author copy](https://sites.cs.ucsb.edu/~daniello/papers/EqColoring.pdf)), the same instances have small treedepth:

* Multicolored Clique with parameter `k` reduces to Number List Coloring on a disjoint union of gadget trees of height two, with colors from six sets indexed by `k` only (Theorem 3).
* Padding with isolated vertices that have one-color lists gives List Equitable Coloring.
* Adding a clique on the `r` colors, joined to every vertex whose list misses that color, gives Equitable Coloring (Theorem 4).

Deleting the clique leaves the forest, so the treedepth is at most `r + 3`, with `r` bounded by a function of `k`. Their problem asks for a proper coloring with at most `r` colors whose classes differ by at most one, while `Equitable` counts all `r` classes, empty ones included. The two can differ in general, but on these instances they agree: the clique forces every proper coloring with at most `r` colors to use all `r`. This matches the remark of Belmonte, Kim, Lampis, Mitsou and Otachi, [Grundy distinguishes treewidth from pathwidth](https://arxiv.org/abs/2008.07425), §1.1, that Equitable Coloring is W[1]-hard for tree-depth by this reduction, "though the result is claimed only for treewidth". The note also cites Appendix A of the ESA 2020 version ([LIPIcs 173, paper 14](https://doi.org/10.4230/LIPIcs.ESA.2020.14)), which was not examined; the arXiv v2 text has no appendix. The account here rests on the construction above. Lean checks none of this: not the hardness of Multicolored Clique, not the correctness of the Fellows et al. reduction, and not the treedepth bound `r + 3`.

**G2. Complexity-class steps (not formalized).** Mathlib has no definitions of FPT, W[1] or FPT Turing reductions, and no machine model for running times. The remaining steps are standard but informal:

* `D` is computed, the primes in `(D, (32(D+1))^4]` are listed, and each `P_p` is built from its explicit description, all in time polynomial in `n` (with `r ≤ n` without loss of generality).
* Each query has polynomial size and parameter at most `r·max(d, r−1) + 2r + 6 + 3r + 9`.
* An FPT algorithm for counting would then decide Equitable Coloring in time `g(d + r)·n^O(1)`.

Outside the headline and not checked: the order-dimension corollary of the note through Joret et al., and the note's structural and residue replays, which were not run because they are fetched scripts.

## Provenance and integration

Incoming draft [#191](https://github.com/derekblair/math-proofs/pull/191) at `485de82d747b3485aa4777e4d701fa2de5404df8` adds one directory, [research/reports/2026-11-29-hasse-treedepth-hardness](research/reports/2026-11-29-hasse-treedepth-hardness/), with the note, 11 Lean files, `check.sh` and two Python replays. Merge `0599d5d5e911f7366550cd4fb8c2889a0c0f6922` first brought in master `b7622164213055638ac43ca57889c26d41ce7f3c` without conflicts. That directory is unchanged, with tree `d20e748dd76bd7301377befc8ac4cd4d81b2d409` at the draft head and after this verification. The note records no checksums. Its Lean files are outside the Lake build and take Claims 14–15 of Eiben et al. as given. By the note's own account they are "supporting theorems, not a formal proof of the original band decomposition for every linear extension, its configuration residues, the query-prime existence or the W[1] class reduction".

This verification adds:

* 17 modules under [lean/MathProofs/HasseTreedepth/](lean/MathProofs/HasseTreedepth/), with the umbrella [HasseTreedepth.lean](lean/MathProofs/HasseTreedepth.lean) and one import in `lean/Mathproofs.lean`.
* The [audit](lean/HasseTreedepthAudit.lean) and the [proof map](lean/docs/hasse-treedepth.md).
* The [paper](preprints/hasse-treedepth-hardness/) and one entry in `CONTENTS.md`.

The prime-window lemmas are ported from the note's `TreedepthPrimeExistence.lean`, and the generators follow its `Arc` list. Everything else was written for this verification; `gadgetForest` shares only its name with the note's forest on an abstract core. Master entries and imports are unchanged.

## Fresh build, audit and replay

Verified on nibbles, 16 December 2026 UTC. The recorded run held an exclusive `flock` on `/tmp/math-lean-build.lock` from start to finish. The smallest free-space sample on the root filesystem was 339,578,953,728 bytes, above the 100 GiB floor. Build outputs went to session scratch. No fetched scripts or hooks ran; the note's `check.sh` and Python replays were not executed. Local verification was independent of GitHub Actions.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on nibbles. All nine of its dependency checkouts matched `lean/lake-manifest.json`. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run, with digest `4aa497c04cadf6856c122e8cff3fabe03946cadbb71108cacef609cdd77ae11d`.
2. Copied the 17 modules, the umbrella, the audit and the pin files into a fresh directory. Compiled from an empty output tree in import order, with only that tree added to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. All 18 module logs were empty. The slowest module, `StalkLevels`, took 20.4 s, and the largest peak memory was 3.21 GB, for `Main`. Every copied input was compared byte for byte with the worktree.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true HasseTreedepthAudit.lean`. Build and audit passed from 12:28:22 to 12:30:48 UTC. Of the 18 explicit `#print axioms` queries, 17 returned exactly `[propext, Classical.choice, Quot.sound]` and `gen_of_covers` uses no axioms. The audit also runs `collectAxioms` on every declaration of the 18 modules, private ones included, and rejects any axiom outside this list.
4. Ran `leanchecker --fresh -v MathProofs.HasseTreedepth`. It replays the umbrella and its whole import closure, Mathlib included, into an empty kernel environment. The replay passed at 12:49:32 UTC with exit 0, after 18 minutes 41 seconds, with peak resident memory 3.25 GB. A replay of the nonexistent module `MathProofs.HasseTreedepth.Missing` was refused with exit 1.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| `HasseTreedepth` including the umbrella | 18 | 1,366 | 1,088 |

```text
modules=18 declarations=1366 theorems=1088 axioms=#[propext, Classical.choice, Quot.sound]
```

The 17 modules, the umbrella and the audit (4,948 lines) contain no `sorry`, `admit`, `native_decide`, `unsafe` or custom `axiom`. The verification changes pass `git diff --check`.

Another lane compiled Lean on this machine throughout without taking this lock. A first run waited before each step until no other Lean process was running. It compiled 16 of the 18 modules with empty logs between 11:15 and 12:20 UTC and was then stopped. The recorded run instead waited before each step for at least 8 GiB of available memory and 4 GiB of free swap. At those checks one to three other Lean processes were running, and at least 20.3 GB was available. Only the recorded run's results are reported above.

## Paper

[Reproduction instructions](preprints/hasse-treedepth-hardness/README.md) give the Tectonic build. The source is LaTeX and uses only packages in Tectonic's cached bundle, so the build needs no network. Two fresh builds with Tectonic 0.17.0, `--only-cached --untrusted`, `SOURCE_DATE_EPOCH=1797379200` and an empty fontconfig file produced identical seven-page PDFs, also identical to the committed file. Another lane's long Lean run held the shared build lock at the time. These light builds (about a second each) therefore used the recipe's `LOCK` parameter with a private lock file. Poppler parsed the PDF 1.5 file and rendered all seven pages without errors. All 20 fonts are embedded Type 1C subsets. Tectonic reported no warnings, and no overfull or underfull boxes. All seven rendered pages were inspected.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-treedepth-hardness/paper.tex) | `5d8bb9091c61aadb17bee4129e543c0a37ee3dd9b60383e268774b36b631cab0` |
| [paper.pdf](preprints/hasse-treedepth-hardness/paper.pdf) | `939cf28c1c8d96f8c3b58930d0cf0d4cd488448d493ffd109d29a7a1ca2d5fe7` |

## Scope

The theorem is the full counting reduction for every finite simple graph and every `r ≥ 1`; it does not assume that `r` divides the number of vertices. Its height bound `3r + 9` improves the note's `3r + 11`. The treedepth bound equals the note's `2r + 6 + r·d'` with `d' = max(d, r − 1)`, the treedepth after padding. The reduction is a Turing reduction with polynomially many queries and is not parsimonious. No claim is made about #W[1]-hardness, feedback vertex set, or treedepth of the comparability graph.
