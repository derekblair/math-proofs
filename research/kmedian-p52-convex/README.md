# Problem 5.2 of Yan–Xie–Huang–Xu: convex K_{2,3} or convex Q3^- in non-median K_{2,4}-free k-median graphs

M. Yan, Y.-T. Xie, Z. Huang, S.-J. Xu, *Modularity and hypercube characterizations for k-median graphs*,
[arXiv:2612.06800](https://arxiv.org/abs/2612.06800) (v1 submitted 4 Dec 2026), Section 5:

> **Problem 5.2.** Does every non-median K_{2,4}-free k-median graph contain a convex Q_3^- or a convex K_{2,3}?

**Attribution.** Problem 5.2 was posed by Yan, Xie, Huang and Xu (arXiv:2612.06800). *Medico* vertices and
*k-median graphs* are due to Hellmuth and Thekkumpadan Puthiyaveedu (arXiv:2304.06453; Ars Math. Contemp. 25 (2025)
#P3.06), who did not pose this question.

**Answer: yes, for every k ≥ 1.** One medico vertex suffices:

> **Theorem.** Let G be a connected graph (finite or infinite) with a vertex μ such that |I(μ,u) ∩ I(μ,v) ∩ I(u,v)| = 1 for all
> distinct u, v ≠ μ. If G is not median and has no K_{2,4}, then G contains a convex K_{2,3} or a convex induced Q_3^-.

The informal proof is in [PROOF.md](PROOF.md). Outline:
1. **Lemma A.** In such a graph every K_{2,3} has its 2-side in layers L−1, L+1 (relative to μ); with K_{2,4}-freeness
   every K_{2,3} is convex. So assume G is K_{2,3}-free.
2. **L1.** If G is K_{2,3}-free with a medico vertex, every *incomplete* induced Q_3^- (no vertex adjacent to all
   three degree-2 vertices) is convex: case analysis on the layers of the Q_3^- relative to μ.
3. **L2.** If every induced Q_3^- is complete, the paper's §3 argument (with "Q_3^--free" weakened to "every Q_3^-
   is complete") gives the quadrangle condition at every root; with K_{2,3}-freeness this forces unique medians
   (Lemma M, self-contained). So a non-median G has an incomplete induced Q_3^-, which is convex by L1.

## Statement fidelity
* `Medico G μ` is Definition 3.1 of Hellmuth–Thekkumpadan Puthiyaveedu for distinct u, v ≠ μ (the omitted cases are
  trivial). A k-median graph (k ≥ 1) is connected and has a medico vertex, so the theorem covers every k ≥ 1.
* Medico graphs are bipartite, so a K_{2,4} *subgraph* is automatically induced; the subgraph reading gives the same
  theorem.
* `IsMedian G`: every triple u, v, w has exactly one vertex in I(u,v) ∩ I(v,w) ∩ I(u,w).
* `IsQ` is an *induced* Q_3^- (9 edges, the other 12 pairs non-adjacent); `IsK23` is an induced K_{2,3}.
  `Convex G S`: I(a,b) ⊆ S for all a, b ∈ S. A convex vertex set induces a convex subgraph, as in the paper.
* **Finiteness is not assumed.** Problem 5.2 (unlike Problem 5.1) does not say "finite", so the main theorem is
  stated for an arbitrary vertex type `V` (intervals are `Set`s; `Medico` and `IsMedian` say "exactly one" via `∃!`).
  `G.Connected` is a hypothesis; the paper notes (§2) that every k-median graph is connected.
* For finite graphs, `P52.Fin.problem_5_2_fin` restates the theorem with `Finset` intervals and `card = 1`, and
  derives it from the general one.
* Paper §2: "A graph G is H-free if it contains no induced subgraph isomorphic to H", so `K24free` (no induced
  K_{2,4}) is the paper's hypothesis verbatim.

## Lean
Seven modules in [`P52/`](P52), importing only Mathlib: `Base` (definitions, medico layer facts), `Conv` (convexity
dispatch), `L1`, `L2` (quadrangle condition), `LM` (Lemma M), `Main` (general theorem), `Fin` (finite restatement). No `sorry`, `axiom`, `native_decide` or
`decide` on large data.

```lean
-- V : Type*, [DecidableEq V]; no Fintype / Finite assumption
theorem P52.problem_5_2 (hc : G.Connected) (hk : ∃ μ, Medico G μ) (hnm : ¬ IsMedian G) (hK24 : K24free G) :
    (∃ t x1 x2 x3 y12 y13 y23, IsQ G t x1 x2 x3 y12 y13 y23 ∧ Convex G {t, x1, x2, x3, y12, y13, y23}) ∨
    (∃ a b c1 c2 c3, IsK23 G a b c1 c2 c3 ∧ Convex G {a, b, c1, c2, c3})
```

`#print axioms` (last lines of `Main.lean` and `Fin.lean`; see [AXIOMS.txt](AXIOMS.txt)):

```
'P52.problem_5_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'P52.Fin.problem_5_2_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A fresh sequential build (empty output directory, modules in dependency order) gave zero errors under two
toolchains. The only warnings are `linter.unusedSimpArgs` style lints.
* Lean v4.35.0 with the Mathlib revision pinned in this repository's `lean/lake-manifest.json` (`56a0058`);
* Lean v4.33.1 with Mathlib `0df444a` (via `lake env lean`).

### Replay
The modules are not yet wired into `lean/lakefile.lean`. Compile them in dependency order with `-o`:

```
cd lean      # Mathlib-enabled project (this repository's lean/, or any v4.33+ Mathlib checkout)
R=$PWD/../research/kmedian-p52-convex; OUT=$(mktemp -d); mkdir -p $OUT/P52
for m in Base Conv L1 L2 LM Main Fin; do
  lake env bash -c "LEAN_PATH=\$LEAN_PATH:$OUT lean --root=$R -o $OUT/P52/$m.olean $R/P52/$m.lean" || break
done
```

`SHA256SUMS` pins the seven `.lean` files. Each module peaks below 1 GiB RSS (largest: `L2`, about 950 MiB).

## Checks (consistency only; the Lean proof is the certificate)
An exhaustive search with nauty `geng -cbq n` (connected bipartite graphs) piped into [`search/kmed52.c`](search/kmed52.c)
looked for graphs that have a medico vertex, are not median, are K_{2,4}-free and have neither a convex K_{2,3} nor
a convex induced Q_3^-. **There were no counterexamples for n ≤ 15.**

| n | graphs | with a medico vertex | non-median | also K_{2,4}-free | counterexamples |
|---|---|---|---|---|---|
| 13 | 2,241,730 | 99,451 | 79,446 | 60,630 | 0 |
| 14 | 31,193,324 | 467,310 | 396,016 | 298,777 | 0 |
| 15 | 575,252,112 (2 slices) | 2,285,978 | 2,028,089 | 1,508,722 | 0 |

Smaller n was also clean. In addition, every incomplete induced Q_3^- in K_{2,3}-free non-median medico graphs
with n ≤ 13 was checked convex (n = 13: 6,513 graphs, 7,427 incomplete Q_3^-, no failures).

## Prior work (checked 2026-12-07, 13:25–13:40 PST)
No prior resolution or competing claim was found. A search cannot prove priority, so this is not an absolute
priority claim.
* **Primary literature:** arXiv API ("k-median graph", "medico"): only the source paper and Hellmuth–Thekkumpadan
  Puthiyaveedu 2023. Semantic Scholar shows no citations of 2612.06800 yet. The source paper itself settles the
  K_{2,3}-free / Q_3^--free cases (its §3–§4) and leaves Problem 5.2 open.
* **Classical tools, not needed here:** the CAT(0)/cube-complex characterisation of median graphs (Chepoi 2000;
  Roller; Gromov's link condition) and the paper's Props 2.4/2.5 (meshed + K_{2,3}-free ⇒ median, cited there from
  the literature). The proof avoids them; Lemma M is self-contained. Sources such as Mulder (1980), Bandelt–Chepoi
  (survey, 2008) and Bandelt–van de Vel–Verheul (1993) treat globally median, modular or weakly modular graphs and
  do not address this question (see the companion P5.1 folder `research/kmedian-regular-hypercube/` for that audit).
* **isitsolved.com:** the /posed, /claims, /latest and /lean pages have no solution or claim for 2612.06800,
  k-median or medico (Problem 5.1 was listed as posed-5459; the Problem 5.2 item was not found on the current /posed
  page).
* **lefttosolve.com** API: no item for "medico"; the "k-median" hits are unrelated (OEIS/MathOverflow median items).
* **GitHub** code/repository search ("2612.06800", "medico median graph", "k-median graph lean"): no related hits.
* The companion P5.1 result (every finite regular k-median graph is a hypercube) is in PR #315.

Gaps: client-rendered sites may hide unindexed claims; Google Scholar was not queried directly; X was not
re-checked for this problem.

## Review status
* **Self-review against the source (2026-12-07, 13:40–14:00 PST).** Re-read 2612.06800v1 (abstract, §1, §2
  definitions, §5). Findings:
  * The k-median definition (≥ k medico vertices, uniqueness for *all* u, v) implies our `∃ μ, Medico G μ`.
  * "H-free" is defined as no *induced* H, matching `K24free`.
  * "Convex Q_3^-" means G[S] ≅ Q_3^- with S convex; `IsQ` lists all 21 vertex pairs (9 edges, 12 non-edges), so it
    is the induced Q_3^-, and `Convex` is the paper's I(u,v) ⊆ S.
  * **Gap found and fixed:** the first version assumed `Fintype V`, but Problem 5.2 does not restrict to finite
    graphs. The formalisation now has no finiteness assumption, and the finite form is a corollary.
* **agy referee:** not done. The agy CLI quota is exhausted until about 12 Dec 2026, so no adversarial model review
  has been run on this proof.
* **R-D Board review:** requested; pending.
* **Human expert review:** pending.
* The Lean kernel check is complete (above); the main fidelity risk is the statement, which reviewers should check
  against 2612.06800v1 §5.

## AI and tool disclosure (Leiden Declaration)
* **Proof discovery, write-up and Lean formalisation:** Grok Bot (Cursor agent), in Derek Blair's research
  workspace, with nauty `geng` and small C/Python checkers (in `search/`).
* **Formal check:** the Lean kernel, toolchains as above, on a shared 8-core, 15.6 GB box.
* **Human review:** not yet done. Accountability: Derek Blair.
* **Release status:** draft. No external submission, author contact or announcement.
