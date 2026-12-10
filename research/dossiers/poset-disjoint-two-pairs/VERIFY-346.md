# VERIFY-346 — verification of PR #346 (restricted 1/3–2/3: chain plus induced disjoint 2+2)

**Verdict: PASS at the merge bar (Lean proof verified + paper PDF made).**

This supersedes the FAIL recorded at commit `da2b765d1`, when the PR contained no Lean. The successor lane math-formalize-346 formalized the headline theorem in this dossier.

- **Lean.** Theorem 1.1 of the paper is `TwoPairs.exists_balanced_pair` in `lean/TwoPairs/Main.lean`.
  - A fresh build into an empty directory exited 0. All 56 modules were compiled with `--trust=0` and warnings as errors.
  - No `sorry`, `admit`, `native_decide` or `axiom` declaration occurs.
  - `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. This holds for the headline theorem and for its profile form `TwoPairs.hasBal_of_profileOK`.
- **Scope of the formal result.** It is the full headline theorem: every finite poset of the class, with no bound on |A|.
  - The exhaustive census is part of the formal proof. The kernel evaluates it through `decide +kernel` in 1,485 blocks.
  - The formal proof sharpens the README's cutoff from L_q ≤ 17 to L_q ≤ 8. The census therefore covers 329,109 normalized profiles instead of 34,051,800. `paper.tex` was rewritten to present this argument.
  - Two statements of the paper are not formalized, and the proof uses neither. One is the converse of Lemma 2.1 (realizability). The other is the second half of Lemma 4.4: the converse inclusion, the count of 329,109 vectors, and the bound max u ≤ 24. The count was checked outside Lean in two ways (see the census section). The split of Table 1 by kind of balanced pair is informational; it comes from `census.cpp` at width 8.
- **PDF.** `paper.pdf` was rebuilt from the rewritten `paper.tex`. It is 12 pages, and the log has no warnings and no overfull or underfull boxes.
- **Caveat on independence.** The lane that wrote the Lean also reviewed it.
  - The kernel check does not depend on the author.
  - Statement fidelity cannot be machine-checked. It rests on reading two definitions in `LinExt.lean` and the theorem in `Main.lean`, about 15 lines of Lean; this lane's reading is below.
  - A fresh-context subagent was pointed at those files and at the paper's statement, without this lane's reading. It judged the statement faithful and found no blocking or minor issue.
  - Its probe (Appendix C) proves an independent restatement, in plain Mathlib terms with linear extensions spelled out, directly from `exists_balanced_pair`. It also instantiates the hypotheses on 2+2 itself (A empty) and on 2+2 with a top element adjoined (A = {⊤}).
  - This lane re-compiled the probe against the final build: exit 0, standard axioms only. Its two cosmetic remarks on the paper's wording were applied.
  - The most useful remaining human review is a read of those 15 lines against Theorem 1.1.

## History

| Lane | Commit | Verdict | Reason |
| --- | --- | --- | --- |
| math-verify-346 | `da2b765d1` | FAIL | No Lean statement of the headline theorem existed. |
| math-formalize-346 | the commit carrying this revision | PASS | Headline formalized; fresh build exit 0; standard axioms only. |

Two earlier formalize sessions on `nibbles` died without pushing anything; one was OOM-killed at 23.8 GB. This session ran on `bakkie`. Every module compile ran in a memory-capped cgroup scope, and the kernel census was split into 45 modules of 9 to 81 block theorems each. The Lean work landed in these milestone commits (2026-12-09, 21:16–22:06 PST), oldest first:

| Commit | Content |
| --- | --- |
| `a4007836d` | gap model, census definitions (W = 8), counting formula |
| `b04abc607` | classifier soundness; census modules generated |
| `cca8845af` | symmetry transfers (exchange of B and C, order duality, chain shift) |
| `ff342efe1` | cutoff u_q ≤ l_q + 8 (threshold, atom and slot lemmas) |
| `914ab3b67` | profile form: every admissible profile has a balanced pair |
| `7fb5faefc` | linear extensions and Pr[x ≺ y]; `ext_pos` |
| `123d107f0` | gap encoding: bijection between linear extensions and the gap model |
| `0599043f3` | Theorem 1.1, axiom audit, build script |

The final commit adds this report, the rewritten paper, the README addendum, docstring cross-references to the paper's numbering, line wraps, and the build script's per-module timing and forbidden-token check.

## Identity and scope

- **Date:** 2026-12-09 America/Los_Angeles (2026-12-10 UTC).
- **Machine:** `bakkie` (Linux x86-64, 16 cores, 62 GiB RAM).
- **PR #346** (draft), head branch `cleveland/poset-disjoint-two-pairs-20261208`.
  - This lane started from the PR head `da2b765d1470f05161aa296e352503d0c20890e0`, on local branch `formalize-346` in the worktree `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-346`.
  - The commits fast-forward the PR branch. Nothing outside the dossier changed (`git diff --stat da2b765d1..HEAD -- . ':!research/dossiers/poset-disjoint-two-pairs'` is empty).
- **Dossier:** `research/dossiers/poset-disjoint-two-pairs/`.
- **The author's computational inputs are unchanged:**

```text
b644c6070b0523bcf552cf92fb347e10a82c752c61fc9a75a4aded8520989b88  census.cpp
17cdc5c57764af5f14666e43e70eb962ee9a15f3288b3b87552d2f1e549d384e  full.log
```

- **README.** `README.md` only gained an appended addendum. Its original text had SHA-256 `bab2a358a7b637a54594a60557e194b1fce0fc25e561a10f648ce7b0f821315e`.

## The theorem

**Paper, Theorem 1.1** (unchanged from the verify lane). Let P be a finite poset whose ground set is the disjoint union of:

- a chain A, possibly empty; and
- a set Q = {b1, b2, c1, c2} such that, in P, b1 < b2, c1 < c2, and b_i ∥ c_j for all i, j ∈ {1, 2}.

Then P has a balanced pair: incomparable x, y with 1/3 ≤ Pr[x ≺ y] ≤ 2/3 for a uniformly random linear extension.

**Lean** (`lean/TwoPairs/Main.lean`, namespace `TwoPairs`):

```lean
theorem exists_balanced_pair {α : Type*} [Fintype α] [PartialOrder α] (b₁ b₂ c₁ c₂ : α)
    (hb : b₁ < b₂) (hc : c₁ < c₂)
    (hbc : ∀ b ∈ ({b₁, b₂} : Set α), ∀ c ∈ ({c₁, c₂} : Set α), ¬ b ≤ c ∧ ¬ c ≤ b)
    (hA : IsChain (· ≤ ·) ({b₁, b₂, c₁, c₂}ᶜ : Set α)) :
    ∃ x y : α, (¬ x ≤ y ∧ ¬ y ≤ x) ∧ 1 / 3 ≤ probLT x y ∧ probLT x y ≤ 2 / 3
```

The statement-level definitions (`lean/TwoPairs/LinExt.lean`) are:

```lean
def LinExt (α : Type*) [Fintype α] [Preorder α] : Set (α → Fin (Fintype.card α)) :=
  {f | Function.Bijective f ∧ StrictMono f}

noncomputable def probLT [Preorder α] (x y : α) : ℚ :=
  (Nat.card {f // f ∈ LinExt α ∧ f x < f y} : ℚ) / (Nat.card (LinExt α) : ℚ)
```

## Statement fidelity

| Lean | Meaning | Paper | Verdict |
| --- | --- | --- | --- |
| `α`, `[Fintype α] [PartialOrder α]` | a finite partial order | the finite poset P | match |
| `hb`, `hc` | b1 < b2 and c1 < c2 | same | match |
| `hbc` | each b_i is incomparable with each c_j | b_i ∥ c_j | match |
| `hA` | the complement of {b1, b2, c1, c2} is a chain | A = P ∖ Q is a chain | match (note 1) |
| `LinExt α` | strictly monotone bijections α → {0, …, \|α\|−1} | linear extensions of P | match (note 2) |
| `probLT x y` | #{f : f x < f y} / #{f}, in ℚ | Pr[x ≺ y], uniform | match (note 3) |
| conclusion | incomparable x, y with 1/3 ≤ probLT x y ≤ 2/3 | balanced pair, inclusive bounds | match |

Notes:

1. **The chain and Q.**
   - Distinctness of b1, b2, c1, c2 is not assumed separately. It follows from `hb`, `hc` and `hbc`: a b_i equal to a c_j would be comparable with itself.
   - A is defined as the complement of Q, so the union is automatically disjoint.
   - α may have exactly four elements (A empty) or arbitrarily many; no hypothesis bounds |A|.
2. **Linear extensions.** A linear extension is a total order extending ≤. Numbering its elements 0, …, |α|−1 in order gives a bijection α → `Fin |α|` that is strictly increasing along <. Conversely, every such bijection defines a linear extension, and the two maps are mutually inverse. Counting `LinExt α` therefore counts linear extensions.
3. **No vacuity.**
   - If α had no linear extension, `probLT` would be 0/0 = 0 in Lean, and the conclusion 1/3 ≤ 0 would fail. So the convention cannot make the statement true for free. For the posets of the theorem, `card_linExt` and `ext_pos` show that linear extensions exist.
   - The hypotheses are satisfiable: with A empty, α is 2+2 and Pr[b1 ≺ c1] = 1/2.
   - The incomparability in the conclusion is also implied by the bounds (`incomp_of_balanced`), but it is stated explicitly.
4. **The paper's prose** (§6 of `paper.tex`, "The statement") describes the same statement, with the complement written α ∖ {b1, b2, c1, c2}.

## Proof structure

The paper (§§2–5) now follows the formal proof step by step; `paper.tex` Table 2 lists the correspondence. Theorem 1.1 is reduced to its **profile form** (Theorem 2.4): every admissible integer profile (l, u) has a balanced pair in the gap model X(l, u). The steps are:

1. **Gap encoding (Lemmas 2.1, 2.2; `Bridge`).**
   - The profile of the poset satisfies `ProfileOK` (`profileOK_of_config`).
   - λ ↦ (κ, K, g) is a bijection from `LinExt α` onto X(l, u) (`extEquiv`).
   - Its explicit inverse ranks α by the key 8g_q + pos_q on Q and 8ρ(a) + 4 on the chain.
   - Every pair event of the poset is a gap-model count (`card_event`, `card_linExt`, `event_cross`, `event_chain`).
   - The chain is never enumerated: a chain element a is handled through its rank ρ(a) = #{chain elements below a}.
2. **Cutoff (Lemmas 3.1–3.4; `Cutoff`).** This is new relative to the README.
   - Thresholds t_q (`threshold`).
   - Atom lemma, by an injection that moves b1 to a lower gap and records the old κ: t_{b1} ≤ l_{b1} + 2 (`atom_b1`). Dually, u_{b2} ≤ t_{b2} + 2 (`atom_b2`).
   - Slot lemma: an injection that shifts the slot of b1 past t (`slot_b1`, `pos_b1_inj`).
   - Together these give L_{b1} ≤ 8 (`cutoff0`). Order duality gives L_{b2} ≤ 8 (`cutoff01`), and exchanging B and C gives the c's (`cutoff`).
3. **Normalization (Lemma 4.1, Definition 4.2, Corollary 4.3; `Symmetry`, `Universe`).**
   - Shift by k = min(l_{b1}, l_{c1}). This is the profile form of ordinal-sum factoring (`hasBal_of_shift`).
   - Then exchange B and C if needed (`hasBal_of_swap`), so that l_{b1} = 0.
4. **Universe and census (Lemma 4.4, Propositions 5.1, 5.2; `Universe`, `Count`, `Classify`, `Census/*`, `CensusAll`).**
   - A normalized profile without a balanced pair has L_q ≤ 8 (`cutoff`), so it lies in the nested ranges (`hasBal_of_normalized`, by `omega`).
   - `censusOk_eq_true` says that `classify` returns `true` on every profile in those ranges. `classify_of_universe` extracts that value for a single profile.
   - `classify_sound` turns `true` into a balanced pair. It rests on the counting formula `card_mono4` and on `ext_eq_total`.
   - The bisection inside `classify` only proposes candidates, so its correctness is not needed.

| File | Lines | SHA-256 | Role |
| --- | ---: | --- | --- |
| `lean/TwoPairs/LinExt.lean` | 143 | `81fe7d7e97d36f518b2dbf110a2b27b89d00d0931c9b4289e2d9c8881432c911` | Statement-level definitions `LinExt`, `probLT`; ranking by a key; `probLT_balanced`, `incomp_of_balanced`. |
| `lean/TwoPairs/Model.lean` | 169 | `822f8362c7ef3a959b727439120c83075401463b0c3a991efd6daef2a862fa02` | Gap model `X`, `ext`, `num`, `Bal`, `HasBal`, `ProfileOK` (Definition 2.3). |
| `lean/TwoPairs/Bridge.lean` | 563 | `2d740e4a2cb7ea6bb7eaac1aa08308b138622db2a24e139854109adfdf57615b` | `Config`, chain ranks, Lemma 2.1(a)(b), gap-encoding bijection, events. |
| `lean/TwoPairs/Symmetry.lean` | 244 | `0eb17c28c07986e89e0e5f3eb00642e8ac5fc9a8f8b9a7ad57ced46aba9ca6bf` | Exchange, duality, shift bijections and transfers. |
| `lean/TwoPairs/Cutoff.lean` | 330 | `99244e086a4687fe79f8d890f342bc330dfa035483268b1866bb2bd00c388cf3` | Lemmas 3.1–3.4. |
| `lean/TwoPairs/CensusDefs.lean` | 135 | `5c72f8fd9a2a75d8ce9ccfc9e017648194ffe1aac8af1978ba3ba454223f5aba` | Mathlib-free kernel-evaluable `classify`, `blockOk`, `grpOk`, `censusOk`, `W = 8`. |
| `lean/TwoPairs/Count.lean` | 289 | `1ac4c67b066cd6cc6f464ee13c4bc6458dd28d25dc5b60129878160307015691` | Proposition 5.1 (`card_mono4`). |
| `lean/TwoPairs/Classify.lean` | 277 | `881942d7f69cc4c7c553fd765fbb5abe6873774ec26186a620d64a3de3625d76` | `ext_eq_total`, cross and chain counts, `classify_sound`. |
| `lean/TwoPairs/Census/G*_*.lean` (45 files) | 5,610 total | `a0e7d3ef3438354d5d79aef8ecad0573b42d87b8c8042fe64cea7f17a5733514` (concatenation in `ls` order) | 1,485 `decide +kernel` block theorems and 45 group theorems. |
| `lean/TwoPairs/CensusAll.lean` | 136 | `0ebb087abac439477b08f73fc66afe4741f865a8fc76dfea7d9267c520c6a650` | `censusOk_eq_true`. |
| `lean/TwoPairs/Universe.lean` | 89 | `d0b5ef8a1578dbef91fa2824d635b89908c252d2b6baf339553a5652956c416e` | Corollary 4.3, Lemma 4.4, Theorem 2.4 (`hasBal_of_profileOK`), `ext_pos`. |
| `lean/TwoPairs/Main.lean` | 78 | `10acef4d4aa8cbbf4607cf6f343bf4ed64d399746c1c9aff5fd3226778a4d7a4` | `config_of`, `exists_balanced_of_config`, `exists_balanced_pair`. |
| `lean/TwoPairs/Axioms.lean` | 7 | `ee480d0b504eaa94cf7ebd0bb0e31fd2f3b1ba777fd3678d5c92d168e3ce262d` | `#print axioms` for the two main theorems. |
| `lean/axioms.out` | 2 | `78abfb7e6ab246a09d1b03c8dc27a21df3d3e3a5cf2a2557c47dd0b326e7f17e` | Expected axiom output; `build-lean.sh` diffs against it. |
| `lean/gen_census.py` | 73 | `f5981a7d5c440c04b1d11974b455e72b6700861e560173b51c51ba8a487699b5` | Generator of `Census/*` and `CensusAll.lean` (untrusted). |
| `lean/build-lean.sh` | 47 | `cd61e996dd4ce039e6fe2b2ca6197f61e45251854236647de3b9f036f8ae583b` | Forbidden-token check, build in dependency order, axiom check. |

## Lean build from clean state

- **Toolchain:** `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. This is the pin `leanprover/lean4:v4.35.0` in the repository's top-level `lean/lean-toolchain`.
- **Mathlib:** `56a005855ea17e0b0958f73ec801ae140b0a1679`, pinned in the top-level `lean/lakefile.lean` and `lean/lake-manifest.json`.
  - The oleans came from the existing cache `/home/derekblair/lean-cache/mathlib-56a00585/packages`.
  - Mathlib was not rebuilt, and no cache was modified.
- **No Lake project or CI change.** The top-level `lean/` Lake project and its CI are untouched. The dossier's Lean files stand alone: `build-lean.sh` compiles them in dependency order with plain `lean`, against the cached Mathlib oleans.
- **Memory.** `build-lean.sh` passes `-M 8000` to every `lean` process. The whole build also ran inside a `systemd-run` scope with `MemoryMax=40G` and no swap. A scratch wrapper, `timed.py`, reported the wall time and the largest `ru_maxrss` of any descendant process (`RUSAGE_CHILDREN`, in KiB).

```text
$ cd research/dossiers/poset-disjoint-two-pairs/lean
$ mkdir <scratch>/fresh3                       # new, empty output directory
$ python3 -I <scratch>/timed.py fresh-build-3 \
    systemd-run --user --scope --quiet -p MemoryMax=40G -p MemorySwapMax=0 \
    -E MATHLIB_PACKAGES=/home/derekblair/lean-cache/mathlib-56a00585/packages \
    -E LEAN=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
    -E JOBS=4 ./build-lean.sh <scratch>/fresh3
== no sorry / admit / native_decide / axiom in the sources
== TwoPairs.CensusDefs (0 s)
   … 45 census modules, 4 in parallel: 5–40 s each, median 21 s, 945 s in total;
     slowest TwoPairs.Census.G8_4 (40 s) …
== TwoPairs.CensusAll (0 s)
== TwoPairs.Model (1 s)
== TwoPairs.Count (2 s)
== TwoPairs.Classify (1 s)
== TwoPairs.Symmetry (3 s)
== TwoPairs.Cutoff (2 s)
== TwoPairs.Universe (1 s)
== TwoPairs.LinExt (0 s)
== TwoPairs.Bridge (5 s)
== TwoPairs.Main (1 s)
== TwoPairs.Axioms
'TwoPairs.exists_balanced_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoPairs.hasBal_of_profileOK' depends on axioms: [propext, Classical.choice, Quot.sound]
== axioms identical to axioms.out; all modules built into <scratch>/fresh3
[fresh-build-3] wall=259.4 rss=2266268KB exit=0
$ echo $?
0
```

- **Output.** The output directory afterwards held 56 oleans: 45 census modules and 11 others.
- **Two earlier fresh builds** gave the same result (exit 0; 265.4 s and 264.1 s). They ran before the final docstring edits and line wraps; the first also predates the build script's per-module timing and its own token check. `git diff 0599043f3 -- lean/TwoPairs` shows only docstring edits and line wraps.

## sorry / admit / native_decide / axiom

```text
$ grep -rnE '\bsorry\b|\badmit\b|native_decide|^[[:space:]]*axiom[[:space:]]' --include='*.lean' lean/TwoPairs
(no output)                         # grep exit 1 = no match
```

- **Count: 0.** `build-lean.sh` runs this check itself and aborts on any match.
- **Comments.** The grep also covers comments, and no comment mentions `sorry`, `admit` or `native_decide`. The only former mention, in `CensusDefs.lean`, was reworded.
- **Warnings.** None. Every module is compiled with `-DwarningAsError=true`, so a linter warning would have failed the build.

## `#print axioms`

```text
'TwoPairs.exists_balanced_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoPairs.hasBal_of_profileOK' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are exactly the standard axioms. On this toolchain, a `native_decide` anywhere in the dependency cone would add an auxiliary axiom to these lists. A one-line test, `theorem t : 2 + 2 = 4 := by native_decide`, reports `'t' depends on axioms: [t._native.native_decide.ax_1_1]`. No such axiom appears.

## The census in the kernel

- **Universe (Lemma 4.4).** u_{b1} ∈ [0,8], l_{c1} ∈ [0,u_{b1}], l_{c2} ∈ [l_{c1},u_{b1}], u_{c1} ∈ [l_{c1},l_{c1}+8], l_{b2} ∈ [0,u_{c1}], u_{b2} ∈ [max(l_{b2},u_{b1}), l_{b2}+8], u_{c2} ∈ [max(l_{c2},u_{c1}), l_{c2}+8], with l_{b1} = 0.
  - These ranges contain 329,109 profiles. That count was checked twice. A direct Python enumeration, seven nested loops over the ranges, gives 329,109 and max u = 24. `census.cpp` with W = 8 gives the same count (below).
  - The formal proof needs only one inclusion: every normalized profile with L_q ≤ 8 lies in the ranges (proved inside `hasBal_of_normalized`).
- **Kernel evaluation.**
  - Each block (u_{b1}, l_{c1}, l_{c2}, u_{c1}) is one theorem `blockOk … = true := by decide +kernel`. There are 1,485 blocks, about 222 profiles each, in 45 modules `Census/G{u_{b1}}_{l_{c1}}` of 9 to 81 blocks.
  - The 45 group theorems and `censusOk_eq_true` are assembled with `allFromR_step`, without re-evaluating `classify`.
  - `classify` is written with `Nat.rec`/`cond`/`Nat.ble` so that kernel reduction stays on literal arithmetic.
  - Memory: the slowest census module, `G8_4`, peaked at 871,396 KiB (0.9 GB) when compiled alone. The build's peak comes from `Bridge`, which imports Mathlib; compiled alone it peaked at 2,254,340 KiB (2.3 GB).
- **Generator reproducibility.** `python3 -I lean/gen_census.py <empty dir>` printed `45 groups, 1485 blocks` and exited 0. Its output equals the committed `TwoPairs/Census/` and `TwoPairs/CensusAll.lean` byte for byte (`diff -r` empty).
- **Cross-check with the author's program at width 8.** A scratch copy of `census.cpp` had its one line `const int W=17;` changed to `const int W=8;`. It was compiled with g++ (GCC) 16.2.1 (`-O3 -std=c++17 -Wall -Wextra`, no diagnostics) and run as `census8 0 8`, exiting 0. A second compile and run gave byte-identical output:

```text
shard 0 profiles 1485 outsider 935 chain 550 unresolved 0
shard 1 profiles 5113 outsider 3491 chain 1622 unresolved 0
shard 2 profiles 11292 outsider 8246 chain 3046 unresolved 0
shard 3 profiles 20132 outsider 15230 chain 4902 unresolved 0
shard 4 profiles 31411 outsider 24090 chain 7321 unresolved 0
shard 5 profiles 44555 outsider 34333 chain 10222 unresolved 0
shard 6 profiles 58632 outsider 45237 chain 13395 unresolved 0
shard 7 profiles 72360 outsider 55464 chain 16896 unresolved 0
shard 8 profiles 84129 outsider 63825 chain 20304 unresolved 0
TOTAL 329109 250851 78258 0
```

These rows are Table 1 of the paper. The width-8 universe is a subset of the width-17 universe that `full.log` already covers with 0 unresolved.

## Paper PDF

- **TeX engine.** Tectonic 0.17.0 at `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`, run offline with `--only-cached --untrusted`; nothing was downloaded or installed.
- **Offline font cache.** The bundle cache on this machine lacks `msam10` and the OT1 sans-serif Latin Modern font. The paper therefore avoids `\complement` and `\mathsf`.
- **Build** (from the dossier directory):

```text
$ SOURCE_DATE_EPOCH=1796774400 /home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --untrusted paper.tex
exit=0
```

- **Diagnostic build.** A separate build with `--keep-logs` reported 0 TeX warnings, 0 overfull or underfull boxes, and no undefined references or citations.
- **Reproducibility.** `SOURCE_DATE_EPOCH=1796774400` is 2026-12-09 00:00:00 UTC, the value the verify lane used. The official build in the dossier and the diagnostic build in the scratchpad gave byte-identical PDFs (`cmp` exit 0). Rebuilding with the command above should reproduce the SHA-256 below.
- **Rendering.** The pages were rendered with `pdftoppm` and inspected.

| File | Pages | Size (bytes) | SHA-256 |
|---|---:|---:|---|
| `research/dossiers/poset-disjoint-two-pairs/paper.pdf` | 12 (letter) | 135,431 | `65edbde84157d68116a0679d51ad89966ec0271b33479003f149605ced410634` |
| `research/dossiers/poset-disjoint-two-pairs/paper.tex` | — | 44,462 | `f6d1228d2bc4629b23702a099a985e40467c6997254e564e52253a8d3b18b6e5` |

**What changed in the paper** relative to the verify lane's 9-page version:

- **Front matter.** The subtitle is now "Computer-assisted draft preprint, formalized in Lean 4". The abstract and the scope paragraph state the formalization, the axioms, the cutoff 8 and the 329,109-profile kernel census.
- **§2.** Lemmas 2.1 and 2.2 are unchanged in substance; the interleavings are now parametrized by (κ, K), as in the Lean. New: the gap model and admissible profiles (Definition 2.3), the profile form (Theorem 2.4) with the reduction of Theorem 1.1 to it, and exchange/duality (Lemma 2.5).
- **§3.** Rewritten as the injection argument of `Cutoff.lean`: thresholds, atoms (t ≤ l + 2), slots, and the cutoff L_q ≤ 8. A remark records the earlier conditioning argument with bound 17.
- **§4.** Normalization is now a shift of profiles (Lemma 4.1). The universe lemma uses width 8 and gives 329,109 profiles with max u ≤ 24.
- **§5.** The counting formula is kept. The decision procedure is now the kernel-evaluated `classify`; the census proposition and Table 1 are at width 8.
- **§6 (new).** The Lean formalization: modules, the statement and its definitions, the correspondence table (Table 2), the census in the kernel, the build and the axioms.
- **§7.** The `census.cpp` replay, the independent recomputation and the brute force, kept as supplementary cross-checks. A trust-base paragraph closes the section.
- **References.** Lean 4 (de Moura–Ullrich, CADE 2021) and mathlib (CPP 2020) were added.

## Supplementary computations from the verify lane (2026-12-09, machine `nibbles`)

The following subsections are kept verbatim from the FAIL report at `da2b765d1`. In that lane they were the main evidence. They now serve as independent cross-checks over the larger width-17 universe, which contains the formal census universe. In them:

- "this lane" and "I" mean math-verify-346;
- "the FAIL above" means that report's verdict;
- lemma numbers refer to the 9-page `paper.tex` at `da2b765d1`. The rewritten paper renumbers its lemmas; Table 2 of the paper maps them to the Lean.

### Review of the README and census by the verify lane

At `da2b765d1` this was the report's "Statement fidelity" section. The Lean statement did not exist then. The notes concern the README's written reduction, which is unchanged.

- **Lean vs. informal:** cannot be assessed, because no Lean statement exists. This is the FAIL above.
- **Informal statement vs. written proof vs. census** — consistent:
  - **Encoding.** The theorem's hypotheses are exactly the profile constraints: 0 ≤ l_q ≤ u_q ≤ n, monotonicity inside each 2-chain, and l_c2 ≤ u_b1, l_b2 ≤ u_c1. I proved the converse (realizability) in `paper.tex` Lemma 2.1. The brute-force check confirmed, for all 29,568 profiles with n ≤ 7, that the encoded relation is a partial order in which Q induces 2+2.
  - **Inclusive bounds.** The "inclusive" 1/3, 2/3 bounds match the checker's `balanced()`, which tests `3a >= e && 3a <= 2e`.
  - **Empty chain.** "A possibly empty" is covered: the all-zero profile is in the universe and is asserted in `main()`.
  - **Normalization.** Normalization (l_b1 = 0 after swapping B and C, n = max(u_b2, u_c2)) loses no case. I checked that every element of A comparable with all of Q is below all of Q or above all of Q, so ordinal-sum factoring removes exactly a prefix and a suffix of A.
  - **Universe.** The loop nest in README §3 / `census.cpp` is exactly equivalent to the constraint set; the equivalence is shown in `paper.tex` Lemma 4.4. My program generated the universe from the predicate instead of the loops, and got the same 34,051,800 profiles in every shard.
- **No weakening or vacuity found.** The hypothesis "induced" (incomparable after transitive closure) is used correctly. The class is nonempty and nontrivial: with A empty, P = 2+2 and Pr[b1 ≺ c1] = 1/2; |A| is unbounded. No hypothesis makes the claim trivial.
- **Written reduction — line-by-line review notes.** None of these affects correctness.
  1. §2, "if t_q is feasible": read this as "if t_q is a legal gap given the deleted-q extension". The bound 3/(3 + t_q − l_q) is correct, and is trivial otherwise.
  2. §2, "By duality, u_z − t_z ≤ 5": this needs the dual threshold of z to equal n − t_z. That holds because Pr[g_z < t_z] < 1/3 < 2/3 < Pr[g_z ≤ t_z]. It is implicit in the README and spelled out in `paper.tex` Lemma 3.3.
  3. §2, "n ≤ Σ L_q ≤ 68" / "at most 72 elements": valid but loose. The normalized universe forces n ≤ 51, and the largest n observed is 51.
  4. §4, "6(69)^4 < 137 million": valid but loose. Widths ≤ 17 give e ≤ 6·18^4 = 629,856, and the largest e observed is 117,612. Every inclusion–exclusion term is below 2·10^6, so int64 is ample.
  5. Typo in §2: "widths17".
  6. `census.cpp` has a stale comment, "Pinned _21 fixture: g_b1[0,101] exceeds table range…". Also, the binary-search variable `f` is assigned inside the loop but that value is never used; it is recomputed after the loop. Both are harmless.
  7. I checked the binary search for completeness. Its invariant gives the least m with 3F(m) ≥ e. A balanced chain pair exists iff that m is balanced, and m = u_q can never test balanced because F(u_q) = e.
- **README "preliminary tests" not re-run.** These are the 10,000 random instances, the 34,461 checks on 547 profiles, and a reviewer's replay of shard 0. Their code is not in the dossier. The full independent recomputation below supersedes them.

### Input hashes (match the README's recorded values)

```
b644c6070b0523bcf552cf92fb347e10a82c752c61fc9a75a4aded8520989b88  census.cpp   (README: same)
17cdc5c57764af5f14666e43e70eb962ee9a15f3288b3b87552d2f1e549d384e  full.log     (README: same)
bab2a358a7b637a54594a60557e194b1fce0fc25e561a10f648ce7b0f821315e  README.md
```

### Replay of the dossier census

Run with g++ (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0. The binary went to the session scratchpad instead of `/tmp/coheight4-census`; that is the only deviation from the README command.

```
$ cd research/dossiers/poset-disjoint-two-pairs
$ g++ -O3 -std=c++17 -Wall -Wextra census.cpp -o /tmp/claude-1000/s/028906148363/scratchpad/census/coheight4-census
compile exit=0, stderr 0 bytes (no warnings)
$ /tmp/claude-1000/s/028906148363/scratchpad/census/coheight4-census 0 17 > replay.stdout 2> replay.stderr
exit=0  wall 2.04 s  stderr 0 bytes
$ diff replay.stdout full.log
(no output)                          # diff exit 0 — byte-identical
sha256(replay.stdout) = 17cdc5c57764af5f14666e43e70eb962ee9a15f3288b3b87552d2f1e549d384e
TOTAL 34051800 24485171 9566629 0
```

### Independent recomputation (new code, different algorithm)

The source is `indep_census.cpp`, SHA-256 `019fd0073d9656e70c95d64159292f1f8b04a11b33b7f6e4c1335724bcbcaa82`, reproduced verbatim in Appendix A. It was written for this lane without reusing `census.cpp` code.

- **Universe:** generated by filtering generous coordinate boxes through an explicit validity predicate: poset conditions, induced 2+2, widths ≤ 17, and l_b1 = 0. The README loop nest is not used.
- **Counts:** a forward/backward lattice-path DP over states (i, S). Here i ∈ [0, n] is the number of chain elements placed and S is one of the 9 downsets of 2+2. The DP gives e(P), every cross numerator, and the full distribution of every gap g_q. It asserts F[n][Q] = B[0][∅] and Σ_i M_q[i] = e, and checks that the comparable-pair counts are 0 or e.
- **Classification:** same semantics as the dossier (1 = some {b_i, c_j} balanced; else 2 = some {q, a_j} balanced; else 0 = unresolved).
- **Side check:** the README §4 inclusion–exclusion formula, re-implemented from its text, is compared with the DP on e(P) and all four cross numerators for **every** profile.

```
$ g++ -O2 -std=c++17 -Wall -Wextra indep_census.cpp -o indep_census     # exit 0, no warnings
$ ./indep_census 0 17 > indep.stdout 2> indep.stderr                     # exit 0, wall 112.9 s, stderr 0 bytes
TOTAL 34051800 24485171 9566629 0 ie_mismatch 0 maxN 51 maxE 117612
$ diff <(sed -E 's/ ie_mismatch [0-9]+$//' indep.stdout | grep '^shard') <(grep '^shard' full.log)
(no output)                          # all 18 shard rows identical
sha256(indep.stdout) = d6398466985e7a3c2334da73a529c40cac26b5fcba7c9aff35ee31f38b2395e4
```

### Brute-force small-case check (third method)

The source is `bruteforce_small.py`, SHA-256 `e00df52fc235348cfb96d1f5451c1c096b309a913b559e341c1f26a808844a88`, reproduced verbatim in Appendix B. It was run with Python 3.12.3 using `python3 -I`.

For each normalized profile with n ≤ NMAX, the script:

1. builds the relation of Lemma 2.1;
2. asserts that the relation is a strict partial order and that every b_i is incomparable with every c_j;
3. enumerates **all** linear extensions by backtracking;
4. asserts that e(P), all four cross numerators, and every chain numerator #{q ≺ a_j} (via the clipped upper endpoint) equal the README inclusion–exclusion values.

| NMAX | profiles | cross-balanced | chain-balanced only | unresolved | exit | wall |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 524 | 499 | 25 | 0 | 0 | 2.3 s |
| 5 | 5,256 | 4,797 | 459 | 0 | 0 | 5.3 s |
| 6 | 13,152 | 11,846 | 1,306 | 0 | 0 | 14.3 s |
| 7 | 29,568 | 26,353 | 3,215 | 0 | 0 | 44.2 s |

## Resource and policy checks (this lane)

- **Memory.**
  - During development every module compile went through a scratch helper that runs `lean` under `systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0` with a 900 s timeout.
  - The final build capped each process at 8000 MB (`lean -M`) and the whole build at 40 GB.
  - The largest single process used 2,266,268 KiB (2.3 GB).
- **Disk.** 1.6 TB free on `/` (19% used).
- **Nothing installed.**
  - No packages, toolchains or TeX bundles were downloaded.
  - Lean 4.35.0 and the Mathlib cache were already on the machine.
  - Tectonic ran with `--only-cached`.
- **Repository.**
  - Commits stay inside the dossier and are pushed to the PR branch `cleveland/poset-disjoint-two-pairs-20261208`, a fast-forward.
  - The PR stays a draft. It was not merged, and no PR comment was posted.
  - The untracked lane brief `BRIEF.md` at the worktree root was not committed.
- **Scratch artifacts** (ephemeral, not in the repo) are under `/tmp/claude-1000/s/474251907433/scratchpad/`:
  - `fresh3/`: the final fresh build output, with `fresh-build-3.log` beside it;
  - `stmt-fidelity-review/`: the statement probe of Appendix C and its output;
  - `w8/`, `w8b/`: the width-8 copy of `census.cpp`, its two compiles and their outputs;
  - `regen2/`: the census modules regenerated from the final tree;
  - `memprobe/`: the single-module memory measurements;
  - `tex2/`: the diagnostic PDF build and page renders.

## Files changed by this lane

| Path (under `research/dossiers/poset-disjoint-two-pairs/`) | Status |
|---|---|
| `lean/TwoPairs/*.lean` (12 files), `lean/TwoPairs/Census/*.lean` (45 files) | new |
| `lean/gen_census.py`, `lean/build-lean.sh`, `lean/axioms.out` | new |
| `paper.tex`, `paper.pdf` | rewritten / rebuilt |
| `VERIFY-346.md` | rewritten (this file; the FAIL report's computational sections and appendices are kept) |
| `README.md` | addendum appended; author's text unchanged |

`census.cpp` and `full.log` are unchanged; their hashes are above.

---

## Appendix A — `indep_census.cpp` (verbatim, SHA-256 019fd007…caa82)

```cpp
// Independent replay of the PR #346 census (verification lane math-verify-346).
// Method differs from the dossier's census.cpp: every count comes from a
// forward/backward lattice-path DP over states (i, S), where i = number of chain
// elements a_1..a_i already placed and S = downset of Q = {b1<b2, c1<c2} placed.
// The universe is generated from the constraint list (generous loop boxes plus an
// explicit validity predicate), not from the dossier's loop nest.
// As a side check, the dossier's inclusion-exclusion count formula is re-implemented
// from the README text and compared with the DP for e(P) and all four cross numerators.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
typedef long long ll;
static const int W = 17;
// Q indices: 0=b1, 1=b2, 2=c1, 3=c2.  below[q] = mask of Q-elements below q.
static const int below[4] = {0, 1, 0, 4};
// The 9 downsets of 2+2 in nondecreasing popcount order (topological for the DP).
static const int masks[9] = {0, 1, 4, 3, 5, 12, 7, 13, 15};

static ll Ftab[64][16], Btab[64][16];

// Poset-validity + normalization predicate (the specification of the universe).
static bool valid(const int l[4], const int u[4]) {
  for (int q = 0; q < 4; q++) if (l[q] < 0 || l[q] > u[q] || u[q] - l[q] > W) return false;
  if (l[0] > l[1] || u[0] > u[1] || l[2] > l[3] || u[2] > u[3]) return false;  // transitivity in each pair
  if (l[3] > u[0] || l[1] > u[2]) return false;  // no forced b/c comparability through the chain
  if (l[0] != 0) return false;                     // normalization (after b<->c swap)
  return true;
}

// Inclusion-exclusion count of weakly increasing gap vectors for one Q-order
// (re-implemented from README section 4).
static ll binom(ll n, int k) {
  if (n < k || n < 0) return 0;
  ll r = 1;
  for (int i = 0; i < k; i++) r = r * (n - i) / (i + 1);
  return r;
}
static ll ie_order(const int l0[4], const int u0[4], const int p[4]) {
  int l[4], u[4];
  for (int i = 0; i < 4; i++) { l[i] = l0[p[i]]; u[i] = u0[p[i]]; }
  for (int i = 1; i < 4; i++) l[i] = std::max(l[i], l[i - 1]);
  for (int i = 2; i >= 0; i--) u[i] = std::min(u[i], u[i + 1]);
  for (int i = 0; i < 4; i++) if (l[i] > u[i]) return 0;
  // sum over the 8 compositions of {1,2,3,4} into consecutive blocks
  ll total = 0;
  for (int cut = 0; cut < 8; cut++) {  // bit k set => block boundary after position k (k=0,1,2)
    ll prod = 1; int start = 0, blocks = 0;
    for (int k = 0; k < 4; k++) {
      bool end = (k == 3) || ((cut >> k) & 1);
      if (end) { prod *= binom((ll)u[start] - l[k] + 1, k - start + 1); start = k + 1; blocks++; }
    }
    total += ((4 - blocks) % 2 ? -prod : prod);
  }
  return total;
}
static const int orders[6][4] = {{0,1,2,3},{0,2,1,3},{0,2,3,1},{2,0,1,3},{2,0,3,1},{2,3,0,1}};

int main(int argc, char** argv) {
  int s0 = argc > 1 ? atoi(argv[1]) : 0, s1 = argc > 2 ? atoi(argv[2]) : W;
  ll T = 0, C1 = 0, C2 = 0, C0 = 0, IEbad = 0, maxE = 0; int maxN = 0;
  for (int ub1 = s0; ub1 <= s1; ub1++) {
    ll t = 0, c1 = 0, c2 = 0, c0 = 0, iebad = 0;
    // Generous boxes containing every value valid() admits (given l_b1 = 0, widths <= W):
    // l_b2 <= u_c1 <= l_c1+W <= l_c2+W <= u_b1+W <= 2W; u_b2 <= l_b2+W <= 3W;
    // l_c1 <= l_c2 <= u_b1 <= W; u_c1 <= l_c1+W <= 2W; u_c2 <= l_c2+W <= 2W.
    // Each 'continue' below skips only tuples that fail a conjunct of valid().
    for (int lb2 = 0; lb2 <= 2 * W; lb2++)
    for (int ub2 = 0; ub2 <= 3 * W; ub2++) {
     if (!(lb2 <= ub2 && ub1 <= ub2 && ub2 - lb2 <= W)) continue;
     for (int lc1 = 0; lc1 <= W; lc1++)
     for (int lc2 = 0; lc2 <= W; lc2++) {
      if (!(lc1 <= lc2 && lc2 <= ub1)) continue;
      for (int uc1 = 0; uc1 <= 2 * W; uc1++) {
       if (!(lc1 <= uc1 && uc1 - lc1 <= W && lb2 <= uc1)) continue;
       for (int uc2 = 0; uc2 <= 2 * W; uc2++) {
      int l[4] = {0, lb2, lc1, lc2}, u[4] = {ub1, ub2, uc1, uc2};
      if (!valid(l, u)) continue;
      int n = std::max(ub2, uc2);
      if (n > maxN) maxN = n;
      // ---- forward DP
      for (int i = 0; i <= n; i++) for (int S = 0; S < 16; S++) { Ftab[i][S] = 0; Btab[i][S] = 0; }
      Ftab[0][0] = 1;
      for (int i = 0; i <= n; i++)
        for (int k = 0; k < 9; k++) {
          int S = masks[k]; ll f = Ftab[i][S]; if (!f) continue;
          if (i < n) { bool ok = true; for (int q = 0; q < 4; q++) if (!((S >> q) & 1) && u[q] <= i) ok = false; if (ok) Ftab[i + 1][S] += f; }
          for (int q = 0; q < 4; q++) {
            if ((S >> q) & 1) continue;
            if ((below[q] & S) != below[q]) continue;
            if (l[q] > i || i > u[q]) continue;
            Ftab[i][S | (1 << q)] += f;
          }
        }
      // ---- backward DP
      for (int i = n; i >= 0; i--)
        for (int k = 8; k >= 0; k--) {
          int S = masks[k];
          if (i == n && S == 15) { Btab[i][S] = 1; continue; }
          ll b = 0;
          if (i < n) { bool ok = true; for (int q = 0; q < 4; q++) if (!((S >> q) & 1) && u[q] <= i) ok = false; if (ok) b += Btab[i + 1][S]; }
          for (int q = 0; q < 4; q++) {
            if ((S >> q) & 1) continue;
            if ((below[q] & S) != below[q]) continue;
            if (l[q] > i || i > u[q]) continue;
            b += Btab[i][S | (1 << q)];
          }
          Btab[i][S] = b;
        }
      ll e = Ftab[n][15];
      if (e <= 0 || e != Btab[0][0]) { fprintf(stderr, "DP inconsistency\n"); return 3; }
      if (e > maxE) maxE = e;
      // ---- cross numerators N[x][y] = #{x before y}, and gap marginals M[q][i] = #{g_q = i}
      ll N[4][4] = {}; static ll M[4][64];
      for (int q = 0; q < 4; q++) for (int i = 0; i <= n; i++) M[q][i] = 0;
      for (int i = 0; i <= n; i++)
        for (int k = 0; k < 9; k++) {
          int S = masks[k]; ll f = Ftab[i][S]; if (!f) continue;
          for (int q = 0; q < 4; q++) {
            if ((S >> q) & 1) continue;
            if ((below[q] & S) != below[q]) continue;
            if (l[q] > i || i > u[q]) continue;
            ll through = f * Btab[i][S | (1 << q)];
            M[q][i] += through;
            for (int y = 0; y < 4; y++) if (y != q && !((S >> y) & 1)) N[q][y] += through;
          }
        }
      for (int q = 0; q < 4; q++) { ll s = 0; for (int i = 0; i <= n; i++) s += M[q][i]; if (s != e) { fprintf(stderr, "marginal mismatch\n"); return 3; } }
      // ---- side check: README inclusion-exclusion vs DP
      {
        ll eie = 0, Nie[4][4] = {};
        for (int o = 0; o < 6; o++) {
          ll z = ie_order(l, u, orders[o]); eie += z;
          for (int a = 0; a < 4; a++) for (int b = a + 1; b < 4; b++) Nie[orders[o][a]][orders[o][b]] += z;
        }
        bool bad = (eie != e);
        for (int x = 0; x < 2; x++) for (int y = 2; y < 4; y++) if (Nie[x][y] != N[x][y]) bad = true;
        if (bad) iebad++;
      }
      // ---- classify: 1 = some cross pair balanced; 2 = else some chain/outsider pair; 0 = none
      auto bal = [&](ll x) { return 3 * x >= e && 3 * x <= 2 * e; };
      int cls = 0;
      for (int x = 0; x < 2 && !cls; x++) for (int y = 2; y < 4 && !cls; y++) if (bal(N[x][y])) cls = 1;
      if (!cls)
        for (int q = 0; q < 4 && !cls; q++) {
          ll cum = 0;  // after adding M[q][j-1]: #{q before a_j} = #{g_q <= j-1}
          for (int j = 1; j <= n; j++) {
            cum += M[q][j - 1];
            if (j <= l[q] && cum != 0) { fprintf(stderr, "comparable-below violated\n"); return 3; }
            if (j > u[q] && cum != e) { fprintf(stderr, "comparable-above violated\n"); return 3; }
            if (j > l[q] && j <= u[q] && bal(cum)) { cls = 2; break; }
          }
        }
      t++; if (cls == 1) c1++; else if (cls == 2) c2++; else {
        c0++; fprintf(stderr, "UNRESOLVED l=%d,%d,%d,%d u=%d,%d,%d,%d e=%lld\n", l[0], l[1], l[2], l[3], u[0], u[1], u[2], u[3], e);
      }
       }  // uc2
      }   // uc1
     }    // lc1, lc2
    }     // lb2, ub2
    printf("shard %d profiles %lld outsider %lld chain %lld unresolved %lld ie_mismatch %lld\n", ub1, t, c1, c2, c0, iebad);
    fflush(stdout);
    T += t; C1 += c1; C2 += c2; C0 += c0; IEbad += iebad;
  }
  printf("TOTAL %lld %lld %lld %lld ie_mismatch %lld maxN %d maxE %lld\n", T, C1, C2, C0, IEbad, maxN, maxE);
  return (C0 || IEbad) ? 2 : 0;
}
```

## Appendix B — `bruteforce_small.py` (verbatim, SHA-256 e00df52f…44a88)

Run as `python3 -I bruteforce_small.py NMAX` for NMAX in {3, 5, 6, 7}.

```python
"""Brute-force sanity check for small normalized profiles (verification lane math-verify-346).

For every normalized profile with n = max(u_b2, u_c2) <= NMAX, build the poset from the
profile (Lemma 2.1 converse), confirm it is a strict partial order in which Q induces 2+2,
enumerate ALL linear extensions by backtracking, and compare:
  * e(P) and every pair numerator against the README inclusion-exclusion formula
    (cross pairs: sum over Q-orders; chain pairs: clipped upper endpoint);
  * the census classification (1 = balanced cross pair, 2 = else balanced chain pair, 0 = none).
"""
import sys
from math import comb

W, NMAX = 17, int(sys.argv[1]) if len(sys.argv) > 1 else 4
ORD = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 2, 3, 1), (2, 0, 1, 3), (2, 0, 3, 1), (2, 3, 0, 1)]


def C(n, k):
    return comb(n, k) if n >= k >= 0 else 0


def ie_order(L, U, p):
    l = [L[i] for i in p]; u = [U[i] for i in p]
    for i in range(1, 4): l[i] = max(l[i], l[i - 1])
    for i in range(2, -1, -1): u[i] = min(u[i], u[i + 1])
    if any(l[i] > u[i] for i in range(4)): return 0
    tot = 0
    for cut in range(8):
        prod, start, blocks = 1, 0, 0
        for k in range(4):
            if k == 3 or (cut >> k) & 1:
                prod *= C(u[start] - l[k] + 1, k - start + 1); start = k + 1; blocks += 1
        tot += -prod if (4 - blocks) % 2 else prod
    return tot


def ie_count(L, U):
    return sum(ie_order(L, U, p) for p in ORD)


def profiles():
    for ub in range(W + 1):
        for lc in range(ub + 1):
            for ld in range(lc, ub + 1):
                for uc in range(lc, lc + W + 1):
                    for lb in range(uc + 1):
                        for u2 in range(max(lb, ub), lb + W + 1):
                            for u4 in range(max(ld, uc), ld + W + 1):
                                if max(u2, u4) <= NMAX:
                                    yield [0, lb, lc, ld], [ub, u2, uc, u4]


def check(L, U):
    n = max(U[1], U[3]); N = 4 + n  # elements 0..3 = b1,b2,c1,c2; 4+i-1 = a_i
    less = [[False] * N for _ in range(N)]
    less[0][1] = less[2][3] = True
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1): less[3 + i][3 + j] = True
        for q in range(4):
            if i <= L[q]: less[3 + i][q] = True
            if i > U[q]: less[q][3 + i] = True
    for x in range(N):  # strict partial order: irreflexive + transitive as given
        assert not less[x][x]
        for y in range(N):
            if less[x][y]:
                assert not less[y][x]
                for z in range(N):
                    if less[y][z]: assert less[x][z], (L, U, x, y, z)
    for bi in (0, 1):
        for cj in (2, 3): assert not less[bi][cj] and not less[cj][bi]
    preds = [sum(1 << x for x in range(N) if less[x][y]) for y in range(N)]
    before = [[0] * N for _ in range(N)]; e = 0; order = []

    def rec(placed):
        nonlocal e
        if placed == (1 << N) - 1:
            e += 1
            for a in range(N):
                for b in range(a + 1, N): before[order[a]][order[b]] += 1
            return
        for y in range(N):
            if not (placed >> y) & 1 and (preds[y] & placed) == preds[y]:
                order.append(y); rec(placed | (1 << y)); order.pop()
    rec(0)
    assert e == ie_count(L, U), ("e", L, U)
    for bi in (0, 1):
        for cj in (2, 3):
            assert before[bi][cj] == sum(ie_order(L, U, p) for p in ORD if p.index(bi) < p.index(cj))
    for q in range(4):
        for j in range(L[q] + 1, U[q] + 1):
            V = list(U); V[q] = j - 1
            assert before[q][3 + j] == ie_count(L, V), ("clip", L, U, q, j)
    bal = lambda x: e <= 3 * x <= 2 * e
    if any(bal(before[bi][cj]) for bi in (0, 1) for cj in (2, 3)): return 1
    if any(bal(before[q][3 + j]) for q in range(4) for j in range(L[q] + 1, U[q] + 1)): return 2
    return 0


cnt = [0, 0, 0]; tot = 0
for L, U in profiles():
    cnt[check(L, U)] += 1; tot += 1
print(f"NMAX {NMAX} profiles {tot} cross {cnt[1]} chain {cnt[2]} unresolved {cnt[0]}")
sys.exit(1 if cnt[0] else 0)
```

## Appendix C — statement probe `Check.lean` (verbatim, SHA-256 de567297…97d78)

- **Origin.** A fresh-context subagent wrote this probe. Its brief pointed it at `LinExt.lean`, `Main.lean` and the paper's statement, without this lane's reading. The probe checks the statement; it is not part of the formalization, and `build-lean.sh` does not build it.
- **What it does.**
  - It prints the elaborated statement with numeral types and instances explicit.
  - It proves a restatement in plain Mathlib vocabulary directly from `exists_balanced_pair`: linear extensions spelled out, rationals explicit, `_root_.IsChain` explicit.
  - It instantiates the hypotheses on 2+2 itself (A empty) and on 2+2 with a top element adjoined (A = {⊤}), and applies the theorem to both.
  - It shows that on a 2-element chain no pair satisfies the conclusion, so the conclusion is not satisfied for free.
- **Command.** It was compiled against the final build's oleans:

```text
$ cd <scratch>/stmt-fidelity-review
$ LEAN_PATH=<Mathlib package lib dirs>:<scratch>/fresh3 lean --trust=0 Check.lean
@TwoPairs.exists_balanced_pair : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : PartialOrder α] (b₁ b₂ c₁ c₂ : α),
  b₁ < b₂ →
    c₁ < c₂ →
      (∀ b ∈ {b₁, b₂}, ∀ c ∈ {c₁, c₂}, ¬b ≤ c ∧ ¬c ≤ b) →
        IsChain (fun x1 x2 => x1 ≤ x2) {b₁, b₂, c₁, c₂}ᶜ →
          ∃ x y, (¬x ≤ y ∧ ¬y ≤ x) ∧ (1 / 3 : ℚ) ≤ TwoPairs.probLT x y ∧ TwoPairs.probLT x y ≤ (2 / 3 : ℚ)
   … (the pp.explicit form and the #print output of LinExt, probLT and IsChain follow) …
'restated' depends on axioms: [propext, Classical.choice, Quot.sound]
'hyps_2plus2' depends on axioms: [propext, Classical.choice, Quot.sound]
'hyps_withTop' depends on axioms: [propext, Classical.choice, Quot.sound]
$ echo $?
0
```

```lean
import TwoPairs.Main
import Mathlib.Data.Fintype.WithTopBot

/-! Statement-fidelity probe (scratch, not part of the repo). -/

-- 1. The elaborated statement with numeral types and instances made explicit.
set_option pp.numericTypes true in
#check @TwoPairs.exists_balanced_pair
set_option pp.numericTypes true in
set_option pp.explicit true in
#check @TwoPairs.exists_balanced_pair
#print TwoPairs.LinExt
#print TwoPairs.probLT
#print IsChain

-- 2. An independent restatement in plain Mathlib vocabulary (no TwoPairs definitions, rationals
--    explicit, `_root_.IsChain` explicit, linear extension spelled out); the formal theorem must
--    inhabit it by definitional unfolding alone.
theorem restated {α : Type*} [Fintype α] [PartialOrder α] (b₁ b₂ c₁ c₂ : α)
    (hb : b₁ < b₂) (hc : c₁ < c₂)
    (hbc : ∀ b ∈ ({b₁, b₂} : Set α), ∀ c ∈ ({c₁, c₂} : Set α), ¬ b ≤ c ∧ ¬ c ≤ b)
    (hA : _root_.IsChain (fun x y : α => x ≤ y) ({b₁, b₂, c₁, c₂}ᶜ : Set α)) :
    ∃ x y : α, (¬ x ≤ y ∧ ¬ y ≤ x) ∧
      (1 : ℚ) / (3 : ℚ) ≤
        ((Nat.card {f : α → Fin (Fintype.card α) //
            (Function.Bijective f ∧ ∀ a a' : α, a < a' → f a < f a') ∧ f x < f y} : ℕ) : ℚ) /
        ((Nat.card {f : α → Fin (Fintype.card α) //
            Function.Bijective f ∧ ∀ a a' : α, a < a' → f a < f a'} : ℕ) : ℚ) ∧
      ((Nat.card {f : α → Fin (Fintype.card α) //
            (Function.Bijective f ∧ ∀ a a' : α, a < a' → f a < f a') ∧ f x < f y} : ℕ) : ℚ) /
        ((Nat.card {f : α → Fin (Fintype.card α) //
            Function.Bijective f ∧ ∀ a a' : α, a < a' → f a < f a'} : ℕ) : ℚ)
        ≤ (2 : ℚ) / (3 : ℚ) :=
  TwoPairs.exists_balanced_pair b₁ b₂ c₁ c₂ hb hc hbc hA

-- 3. Non-vacuity, A empty: P = 2+2 itself (disjoint sum of two 2-chains).
theorem hyps_2plus2 : ∃ b₁ b₂ c₁ c₂ : Fin 2 ⊕ Fin 2, b₁ < b₂ ∧ c₁ < c₂ ∧
    (∀ b ∈ ({b₁, b₂} : Set (Fin 2 ⊕ Fin 2)), ∀ c ∈ ({c₁, c₂} : Set (Fin 2 ⊕ Fin 2)),
      ¬ b ≤ c ∧ ¬ c ≤ b) ∧
    IsChain (· ≤ ·) ({b₁, b₂, c₁, c₂}ᶜ : Set (Fin 2 ⊕ Fin 2)) ∧
    ({b₁, b₂, c₁, c₂}ᶜ : Set (Fin 2 ⊕ Fin 2)) = ∅ := by
  have hE : ({.inl 0, .inl 1, .inr 0, .inr 1}ᶜ : Set (Fin 2 ⊕ Fin 2)) = ∅ := by
    ext x; rcases x with i | i <;> fin_cases i <;> simp
  refine ⟨.inl 0, .inl 1, .inr 0, .inr 1, Sum.inl_lt_inl_iff.2 (by decide),
    Sum.inr_lt_inr_iff.2 (by decide), ?_, ?_, hE⟩
  · intro b hb c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
  · rw [hE]; exact Set.pairwise_empty _

-- 4. Non-vacuity, A nonempty: 2+2 with a top element adjoined (A = {⊤}).
theorem hyps_withTop : ∃ b₁ b₂ c₁ c₂ : WithTop (Fin 2 ⊕ Fin 2), b₁ < b₂ ∧ c₁ < c₂ ∧
    (∀ b ∈ ({b₁, b₂} : Set (WithTop (Fin 2 ⊕ Fin 2))),
      ∀ c ∈ ({c₁, c₂} : Set (WithTop (Fin 2 ⊕ Fin 2))), ¬ b ≤ c ∧ ¬ c ≤ b) ∧
    IsChain (· ≤ ·) ({b₁, b₂, c₁, c₂}ᶜ : Set (WithTop (Fin 2 ⊕ Fin 2))) ∧
    (⊤ : WithTop (Fin 2 ⊕ Fin 2)) ∈ ({b₁, b₂, c₁, c₂}ᶜ : Set (WithTop (Fin 2 ⊕ Fin 2))) := by
  have hE : ({((Sum.inl 0 : Fin 2 ⊕ Fin 2) : WithTop _), ((Sum.inl 1 : Fin 2 ⊕ Fin 2) : WithTop _),
      ((Sum.inr 0 : Fin 2 ⊕ Fin 2) : WithTop _), ((Sum.inr 1 : Fin 2 ⊕ Fin 2) : WithTop _)}ᶜ :
      Set (WithTop (Fin 2 ⊕ Fin 2))) = {⊤} := by
    ext x
    induction x using WithTop.recTopCoe with
    | top => simp
    | coe x => rcases x with i | i <;> fin_cases i <;> simp
  refine ⟨((Sum.inl 0 : Fin 2 ⊕ Fin 2) : WithTop _), ((Sum.inl 1 : Fin 2 ⊕ Fin 2) : WithTop _),
    ((Sum.inr 0 : Fin 2 ⊕ Fin 2) : WithTop _), ((Sum.inr 1 : Fin 2 ⊕ Fin 2) : WithTop _),
    WithTop.coe_lt_coe.2 (Sum.inl_lt_inl_iff.2 (by decide)),
    WithTop.coe_lt_coe.2 (Sum.inr_lt_inr_iff.2 (by decide)), ?_, ?_, ?_⟩
  · intro b hb c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [WithTop.coe_le_coe]
  · rw [hE]; exact Set.subsingleton_singleton.isChain
  · rw [hE]; rfl

-- 5. The theorem applies to both witnesses (instances resolve, no hidden side conditions).
example : ∃ x y : Fin 2 ⊕ Fin 2, (¬ x ≤ y ∧ ¬ y ≤ x) ∧
    1 / 3 ≤ TwoPairs.probLT x y ∧ TwoPairs.probLT x y ≤ 2 / 3 := by
  obtain ⟨b₁, b₂, c₁, c₂, h1, h2, h3, h4, -⟩ := hyps_2plus2
  exact TwoPairs.exists_balanced_pair b₁ b₂ c₁ c₂ h1 h2 h3 h4
example : ∃ x y : WithTop (Fin 2 ⊕ Fin 2), (¬ x ≤ y ∧ ¬ y ≤ x) ∧
    1 / 3 ≤ TwoPairs.probLT x y ∧ TwoPairs.probLT x y ≤ 2 / 3 := by
  obtain ⟨b₁, b₂, c₁, c₂, h1, h2, h3, h4, -⟩ := hyps_withTop
  exact TwoPairs.exists_balanced_pair b₁ b₂ c₁ c₂ h1 h2 h3 h4

-- 6. Conclusion is not trivially satisfiable: on a 2-chain, no pair satisfies it
--    (so neither the 0/0 convention nor anything else makes it hold for free).
example : ¬ ∃ x y : Fin 2, (¬ x ≤ y ∧ ¬ y ≤ x) ∧
    1 / 3 ≤ TwoPairs.probLT x y ∧ TwoPairs.probLT x y ≤ 2 / 3 := by
  rintro ⟨x, y, ⟨hxy, hyx⟩, -⟩
  exact hxy (le_of_not_ge hyx)

#print axioms restated
#print axioms hyps_2plus2
#print axioms hyps_withTop
```
