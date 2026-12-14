# VERIFY-301: Erdős #902, no 20-flip repair of vertex-deleted Paley 67

## Verdict history

| Date | Lane | Head examined | Verdict |
|---|---|---|---|
| 2026-12-09 | `math-verify-301` | `99991fe2fd14` (report committed in `758751e95`) | **FAIL headline.** Only the coverage-budget arithmetic (`CoverBudget.lean`) was in Lean. The headline rested on external Python/C++ and a prose reduction. Full report: Part I below, unchanged. |
| 2026-12-10 | `math-formalize-301` | the commit adding this Part II (Lean modules as of `f86b61a91`) | **PASS.** The headline is stated as `PaleyRepair.Headline` and proved as `PaleyRepair.headline`, kernel-checked with only `propext`, `Classical.choice` and `Quot.sound`. Report: Part II. |

Part II supersedes Part I where they differ. Part I describes the state before this lane, in particular:

- §2, the rows marked "not formalized";
- §9.2, which says CI does not build the module;
- §10, on what would close the gap.

# Part II: formalization lane `math-formalize-301` (nibbles), 2026-12-10

- **Brief.** Formalize the headline in Lean, in this priority order:
  1. definitions and the statement;
  2. kernel-checked facts;
  3. the covering relaxation and the gain ≥ 16 reduction;
  4. the residual searches, as kernel-checked certificates.

  Also import the modules into the default build target.
- **Start.** Branch `peter/erdos902-paley67-repair-20261204` at `758751e95`, fetched and confirmed.
- **Lane commits.**
  - `70cf05b0d`: definitions, model, Paley S₄, holes, symmetry.
  - `f86b61a91`: profiles, relaxation, certificates, headline.
  - `41675ce53`: this report, docs, paper, catalogue, the placement of the imports, and a docstring correction in `Statement.lean`.
  - A last commit that records the CI runs of `41675ce53` (§II.8). It changes only this file.
- **Toolchain.** `lean/lean-toolchain` is `leanprover/lean4:v4.35.0`; the binary reports `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. Mathlib is at `56a005855ea17e0b0958f73ec801ae140b0a1679`, per `lean/lake-manifest.json`. Nothing was installed and no pin was changed.

## Verdict: PASS (headline formalized and kernel-checked)

- **The theorem.** `theorem PaleyRepair.headline : PaleyRepair.Headline` is in `lean/MathProofs/Erdos902/PaleyRepair/Main.lean`. It proves that, for every vertex `v` of the Paley tournament of order 67, no tournament obtained from `P₆₇ − v` by reversing at most 20 arcs has property `S₄`. This is the PR's headline (Part I §1, claims 1–4), and the statement is faithful (§II.1).
- **Axioms.** `#print axioms PaleyRepair.headline` prints `[propext, Classical.choice, Quot.sound]` (§II.4). Every step of the proof is a Lean theorem.
- **Forbidden constructs.** The development contains no `sorry`, `admit` or `native_decide`, and no `axiom`, `opaque`, `implemented_by` or `extern` declarations (§II.5). Every finite fact is proved by kernel evaluation: `decide +kernel` for the large checks, and `decide` for small ones.
- **Builds and checks.**
  - All 15 modules built fresh, one at a time, into an empty output directory, each with exit 0 and no warnings (§II.3).
  - `leanchecker` replayed all 15 modules with exit 0 (§II.6).
  - The kernel refutes seven perturbed checks, the negative controls (§II.7).
  - GitHub Actions built the default target, which now imports the whole development, on each lane commit through `41675ce53` and on its merge with master (§II.8).
- **External computation.** The PR's C++/Python computations are no longer premises of the result. Scripts outside Lean now only print literal tables and certificates, and the kernel re-checks both (§II.9).
- **What remains trusted.**
  - The Lean kernel.
  - The Mathlib definitions that the statement uses: `ZMod 67`, `IsSquare`, `Finset`, `Finset.card`, and `Fintype` on subtypes and products.
  - The reading of `Statement.lean` as the informal headline. The file contains only these definitions and the membership lemma `mem_reversedArcs` (§II.1).
- **What is not claimed.**
  - No exclusion of S₄ tournaments on 66 vertices in general, no bound on f(4), and nothing about radii above 20.
  - The exact profile maxima are computed but not Lean-checked, and the proof does not use them. These are equality with the tables, the values at gains 16 and 17, and the knapsack maximum 318. Lean proves only the upper bounds it needs.
- **Paper.** `preprints/erdos-902-paley67-repair/paper.pdf` was rebuilt (10 pages). It states the theorem unconditionally, as the Lean theorem, and lists exactly what is checked (§II.10).

## II.1 Statement fidelity

Elaborated statement, as printed by the audit driver (§II.4):

```text
def PaleyRepair.Headline : Prop :=
∀ (v : ZMod 67) (S : { z // z ≠ v } → { z // z ≠ v } → Prop),
  PaleyRepair.IsTournament S →
    (PaleyRepair.reversedArcs (PaleyRepair.paleyDel v) S).card ≤ 20 → ¬PaleyRepair.HasSchutte 4 S
PaleyRepair.headline : PaleyRepair.Headline
```

The definitions it uses, from `Statement.lean`, verbatim apart from docstrings:

```lean
def paley (x y : ZMod 67) : Prop := x ≠ y ∧ IsSquare (y - x)

structure IsTournament {α : Type*} (R : α → α → Prop) : Prop where
  irrefl : ∀ x, ¬ R x x
  asymm : ∀ x y, R x y → ¬ R y x
  total : ∀ x y, x ≠ y → R x y ∨ R y x

def HasSchutte {α : Type*} (k : ℕ) (R : α → α → Prop) : Prop :=
  ∀ s : Finset α, s.card = k → ∃ w, ∀ x ∈ s, R w x

open Classical in
@[irreducible] noncomputable def reversedArcs {α : Type*} [Fintype α] (R S : α → α → Prop) :
    Finset (α × α) :=
  Finset.univ.filter fun p => R p.1 p.2 ∧ S p.2 p.1

def paleyDel (v : ZMod 67) (x y : {z : ZMod 67 // z ≠ v}) : Prop := paley x.1 y.1
```

| Informal ingredient | Lean | Check |
|---|---|---|
| Paley tournament on ℤ/67: x → y iff y − x is a nonzero square | `paley`. `IsSquare` includes 0, and `x ≠ y` excludes it. | Faithful. `paley_isTournament` proves it is a tournament. |
| Deleting a vertex v | `paleyDel v`, on the subtype `{z // z ≠ v}` | Faithful; every v is quantified. |
| A repair: any tournament on the same vertex set | `S` with `IsTournament S` | Faithful. |
| Number of reversed arcs | `(reversedArcs (paleyDel v) S).card`: the arcs x → y of `P₆₇ − v` with y → x in `S` | For two tournaments these are exactly the pairs on which they disagree, one ordered pair per reversed arc. |
| Property S₄ | `HasSchutte 4 S`: every 4-set has a `w` with `S w x` for all its members | Faithful; irreflexivity forces `w ∉ s`. |
| Headline | `Headline` | Faithful, with no extra hypotheses. |

`reversedArcs` is marked `@[irreducible]` so that elaboration never unfolds `Finset.univ` on a product type, which had caused recursion-depth failures. This does not change its value, and `mem_reversedArcs` is proved from the definition by `unfold`.

## II.2 Proof architecture

All modules are in `lean/MathProofs/Erdos902/`. Line counts and SHA-256 hashes are in §II.3.

| Module | Key declarations | Role |
|---|---|---|
| `PaleyRepair/Statement` | `paley`, `IsTournament`, `HasSchutte`, `reversedArcs`, `paleyDel`, `Headline` | public definitions only |
| `PaleyRepair/Kernel` | `allL`, `allSubF` and their `_iff` specifications | Boolean scan combinators for the kernel checks |
| `PaleyRepair/Model` | `T_iff_paley`, `InA_iff`, `paley_isTournament`, `toFS` | `V = Fin 66`, with `i ↦ (i : ZMod 67)`; the deleted vertex is 66 = −1. Bitmask tables, each re-checked against its definition. |
| `PaleyRepair/Transport` | `isTournament_pull`, `hasSchutte_pull_iff`, `card_reversedArcs_pull`, `card_reversedArcs_pull_auto` | transport along bijections and automorphisms |
| `PaleyRepair/PaleyS4` | `paley_hasSchutte4` | P₆₇ has S₄: all C(67,4) four-sets, in 9 chunks. Context only; `headline` does not use it. |
| `PaleyRepair/Holes` | `holes_card`, `mem_holes_iff`, `subset_A_of_mem_holes` | Exactly 330 holes, all inside A: an explicit list, checked complete against all C(66,4) four-sets in 9 chunks. |
| `PaleyRepair/Symmetry` | `Auto`, `mulAuto`, `exists_auto` | the multipliers z ↦ s(z+1)−1 are automorphisms preserving A, transitive on A (base 0) and on B (base 1) |
| `PaleyRepair/Trie` | `Trie.Z_build`, `Trie.checkZ_sound` | count tries over Boolean patterns, and a pruned subset check |
| `PaleyRepair/Cover` | `M`, `need`, `cov`, `card_M`, `Mlist_zero_length` (16), `Mlist_one_length` (17), `cov_map` | centre data and its invariance under automorphisms |
| `PaleyRepair/Profile` | `cov_eq_Z`, `profile_check_zero`, `profile_check_one`, `profile_bound` | cov_w(G) ≤ tableA/tableB at \|G\| for G ⊆ M w and \|G\| ≤ 15 |
| `CoverBudget` | `no_cover330_from_table` | the knapsack lemma (unchanged from the PR) |
| `PaleyRepair/Relaxation` | `Gset`, `sum_card_Gset_le`, `holes_card_le_sum_cov`, `exists_big_gain` | in a repair with S₄, some centre has at least 16 reversed arcs |
| `PaleyRepair/Search` | `cutOK`, `isOpt`, `child`, `checkCert`, `five_dominators`, `cut_sound`, `branch_option`, `checkCert_sound`, `inv_seedState` | the certificate checker and its soundness |
| `PaleyRepair/Certificates` | `certA`, `certsB`, `certA_checks`, `seedOkB_0`…`seedOkB_16`, `seedOkB_all` | the 18 seeds, each refuted by a depth-1 certificate: one branch plus 46 cuts, 846 nodes in all |
| `PaleyRepair/Main` | `seed_zero`, `seed_one`, `card_Gset_pull`, `no_repair_fin66`, `shiftEquiv`, `pull_shift_paleyDel`, `headline` | assembly, and translation of P₆₇ − v onto P₆₇ − 66 |

There are two differences from the PR's argument:

- **18 seeds, not 19.** The PR's 17-arc seed S_B contains each 16-arc seed S_B^{−x}, so it needs no separate refutation.
- **Certificates replace the search.** The residual C++ search (654,187 nodes in `STAR20-FAST.log`) is replaced by depth-1 certificates with 846 nodes in total. In each certificate the branching 4-set contains the centre, so the 16 seed tails are blocked, and the other 46 vertices are all options within the remaining budget of 4.

## II.3 Fresh build (repository pin, empty output directory)

**Load path.** Mathlib and its dependencies come from a `lake` build of the same eight package revisions that `lean/lake-manifest.json` pins:

| Package | Revision |
|---|---|
| mathlib | `56a005855ea1` |
| batteries | `66e469188fe0` |
| aesop | `4a174c490d87` |
| Qq | `dce0ad79c486` |
| proofwidgets | `df72b022e558` |
| plausible | `dfa4f38190d0` |
| LeanSearchClient | `d6b4c7be5be7` |
| importGraph | `a41f0e9a4dea` |

That build lives in the sibling worktree `math-verify-293`, whose manifest pins the same revisions. Its `.lake` directory was hardlinked into the scratchpad and used read-only. Nothing was installed or downloaded.

**Command.** Each module was compiled with the command below, one at a time and in dependency order. The working directory was `lean/`, and `TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0`. `$OUT` was created empty before the first module. Each run was wrapped in `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` and `timeout 3600`.

```sh
env LEAN_PATH="$TC/lib/lean:$PKGS/{mathlib,batteries,aesop,Qq,proofwidgets,plausible,LeanSearchClient,importGraph}/lean:$OUT" \
  "$TC/bin/lean" -R . -o "$OUT/MathProofs/Erdos902/<M>.olean" -i "$OUT/MathProofs/Erdos902/<M>.ilean" \
  MathProofs/Erdos902/<M>.lean
```

| Module | Lines | SHA-256 | Exit | Wall | Max RSS (KiB) |
|---|---:|---|---:|---:|---:|
| `CoverBudget` | 89 | `96637fe0f532ea3c8a712bdecca5ce27d9207598af99eac8f77cdd6500783fa0` | 0 | 0.48 s | 760,260 |
| `PaleyRepair/Statement` | 67 | `2b2ccff27923eb82bc721f7e368f529df0905f56c27b4740bcb23ec6468a5dc4` | 0 | 0.76 s | 1,881,728 |
| `PaleyRepair/Kernel` | 145 | `1d9be00080a75f1339f01570c8de0c5d6ff9d25fbadbd2b43e9a58e68f0c57c4` | 0 | 0.77 s | 1,655,448 |
| `PaleyRepair/Model` | 221 | `0662b7d5b100c64a5c81b964e1ad3187d35ed081608faaf843363dda1f3d4814` | 0 | 1.76 s | 1,979,136 |
| `PaleyRepair/Transport` | 65 | `2c5c0f439547d39ef88b8b6b20bc65a1f927059fd25ee0c743c9fbbc804bf54f` | 0 | 0.76 s | 1,887,144 |
| `PaleyRepair/PaleyS4` | 111 | `4c78d0824a7f10aae243d485b2777e57cbf169fb9fa10950fdde426510b1f012` | 0 | 23.27 s | 2,490,320 |
| `PaleyRepair/Holes` | 271 | `fa59da3ea1cd9dd0dd327f23ad650fa1f50a44618d4ab69360b0f45b365285f4` | 0 | 43.41 s | 4,352,680 |
| `PaleyRepair/Symmetry` | 196 | `8b5b0df9db8ee84bfdf21ea6a13f0f6b54631d408f52f8101f228a8a108607ed` | 0 | 0.99 s | 1,930,936 |
| `PaleyRepair/Trie` | 244 | `5fa5903a240fff1a8fad33296742fa263780071bfc667dd2bc0cf319bc6df8a7` | 0 | 0.93 s | 1,542,988 |
| `PaleyRepair/Cover` | 142 | `15d722303fc99245444f930551ff969e89f36ba77dca76d301a408f79e6f5a3d` | 0 | 0.99 s | 2,033,876 |
| `PaleyRepair/Profile` | 167 | `cfc3edfac48406e5cede5f9bf6daeef0cae1ac1737f8a5bea7d5aca9236a7a4b` | 0 | 17.01 s | 4,160,812 |
| `PaleyRepair/Relaxation` | 120 | `4a735214ed3a3d7fe8a77dad550f151f5a74ce8d86c93771ec87ee9cf5da5795` | 0 | 0.96 s | 2,052,376 |
| `PaleyRepair/Search` | 448 | `48202cbddabba28852e4b70f0a3b1731a159d4c02c05a8c62d81e64ae8bb2599` | 0 | 1.18 s | 1,936,324 |
| `PaleyRepair/Certificates` | 203 | `546197d8acbe695b9ff81b33d02b7cceb590f7d9f0b23be9037d79731930f01d` | 0 | 30.28 s | 2,579,792 |
| `PaleyRepair/Main` | 152 | `bf1493b96e372f67a47f16ec378337a27b29b4c868afb2db55b4aee798180b32` | 0 | 1.01 s | 2,056,772 |

The runs went from 10:16:46Z to 10:18:51Z on 2026-12-10, about 2.1 minutes in total. An earlier fresh run, from 09:55:25Z to 09:57:31Z, gave the same exits and messages. It was made before a docstring-only correction to `Statement.lean`, and its sources are the ones that CI built at `f86b61a91`.

**Output.** The `lean` compiler printed no warnings. The only messages are the files' own `#print axioms` lines: three from `CoverBudget`, unchanged from Part I §3, and three from `Main`:

```text
'PaleyRepair.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.no_repair_fin66' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.holes_card' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The hashes above are those of the sources in the final commit.

**Splitting the large checks.** The heavy kernel checks are split into chunks of at most about 10⁵ four-sets each:

- `PaleyS4`: `quadsFrom_chunk*`;
- `Holes`: `holesFrom_chunk*`;
- `Certificates`: one declaration per seed.

Single-declaration versions of the C(66,4) and C(67,4) scans had reached 8.4 GB of RSS.

## II.4 Axiom audit

The driver `AuditFormalize301.lean` (sha256 `2dc87d6a8b8e9e47d0a2a93f5cc55e9b78e47da1b8373558e798ecba8f7b9a8c`) imports `PaleyRepair.Main` and `PaleyRepair.PaleyS4` from the fresh build. Its source is in Appendix C. It exited **0** (0.85 s). Recorded output, after the statement printed in §II.1:

```text
'PaleyRepair.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.no_repair_fin66' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.pull_shift_paleyDel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.seed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.seed_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.certA_checks' depends on axioms: [propext, Quot.sound]
'PaleyRepair.seedOkB_all' depends on axioms: [propext, Quot.sound]
'PaleyRepair.checkCert_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.cut_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.branch_option' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.five_dominators' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.inv_seedState' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.exists_big_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.holes_card_le_sum_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.sum_card_Gset_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.cov_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.exists_auto' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.holes_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.mem_holes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.subset_A_of_mem_holes' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.T_iff_paley' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.InA_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.paley_isTournament' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.paley_hasSchutte4' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaleyRepair.no_cover330_from_table' depends on axioms: [propext, Quot.sound]
```

All of these lie within the standard set {`propext`, `Classical.choice`, `Quot.sound`}. None mentions `sorryAx` or `Lean.ofReduceBool`.

## II.5 Source scan (forbidden constructs)

The scan covers the 14 `PaleyRepair/*.lean` files and `CoverBudget.lean`. grep exit 1 means no match.

```text
$ grep -nwE "sorry|admit|native_decide|sorryAx" <files>
exit=1
$ grep -nE "^\s*((private|protected|noncomputable|unsafe|partial)\s+)*(axiom|opaque)\b" <files>
exit=1
$ grep -nwE "unsafe|implemented_by|extern|ofReduceBool|trustCompiler" <files>
exit=1
$ grep -nE "Lean\.Elab|decide := true|@\[extern|@\[implemented_by" <files>
exit=1
$ grep -n "set_option" <files>
exit=1
```

A substring variant without `-w` matched only the word "external" in the `Certificates.lean` module docstring.

Finite facts are proved by `decide +kernel` (58 occurrences) or by plain `decide`, which the kernel also checks, for small facts such as `InA 0` and `(-1 : ZMod 67) = 66`.

## II.6 Independent kernel replay (`leanchecker`)

`leanchecker` is from the pinned toolchain. It ran with `PATH=$TC/bin:$PATH` and `LEAN_PATH` = the build path plus the fresh output, one module at a time, under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`:

| Module | Exit | Wall | Max RSS (KiB) |
|---|---:|---:|---:|
| `MathProofs.Erdos902.CoverBudget` | 0 | 1.19 s | 692,200 |
| `…PaleyRepair.Statement` | 0 | 0.95 s | 1,605,140 |
| `…PaleyRepair.Kernel` | 0 | 0.90 s | 1,380,044 |
| `…PaleyRepair.Model` | 0 | 1.78 s | 1,704,100 |
| `…PaleyRepair.Transport` | 0 | 0.96 s | 1,605,408 |
| `…PaleyRepair.PaleyS4` | 0 | 21.99 s | 2,204,188 |
| `…PaleyRepair.Holes` | 0 | 39.17 s | 4,026,704 |
| `…PaleyRepair.Symmetry` | 0 | 1.32 s | 1,627,104 |
| `…PaleyRepair.Trie` | 0 | 0.90 s | 1,250,904 |
| `…PaleyRepair.Cover` | 0 | 1.18 s | 1,720,644 |
| `…PaleyRepair.Profile` | 0 | 18.31 s | 3,848,080 |
| `…PaleyRepair.Relaxation` | 0 | 1.51 s | 1,740,100 |
| `…PaleyRepair.Search` | 0 | 1.05 s | 1,614,248 |
| `…PaleyRepair.Certificates` | 0 | 28.60 s | 2,166,908 |
| `…PaleyRepair.Main` | 0 | 1.10 s | 1,738,124 |
| negative control `…PaleyRepair.NoSuchModule` | 1 | 0.53 s | `uncaught exception: Could not find any oleans for: MathProofs.Erdos902.PaleyRepair.NoSuchModule` |

The replay times of the four heavy modules match their elaboration times. So the replay re-evaluated the `decide +kernel` proofs rather than trusting the `.olean` files.

## II.7 Negative controls

The scratch file `NegControls.lean` (sha256 `a4f3f7b568a05d070a856e6d1acb8b51e311d0be6d473d9e2d411982e193183d`; not committed, source in Appendix D) proves with `decide +kernel` that each perturbed check evaluates to `false`. It exited **0** in 11.20 s (max RSS 2,891,784 KiB) and printed only `'PaleyRepair.NegControls.bad_seed' depends on axioms: [propext, Quot.sound]`.

| Control | Perturbation | Kernel result |
|---|---|---|
| `bad_first` | first cut triple of `certA` replaced by `[0, 1, 2]` | `checkCert … = false` |
| `bad_drop` | last cut of `certA` removed | `false` |
| `bad_extra` | one extra cut appended to `certA` | `false` |
| `bad_otherQ` | branching set `[0, 1, 2, 19]` replaced by `[0, 1, 2, 3]` | `false` |
| `bad_seed` | seed `S_A` with one arc removed (15 arcs) | `false` |
| `bad_tableA` | `tableA[15]` lowered from 256 to 255 | `Trie.checkZ … = false` |
| `bad_tableB` | `tableB[7]` lowered from 84 to 83 | `Trie.checkZ … = false` |

The tables are tight: a brute force over all subsets of M(0) and M(1) gives maxima equal to `tableA` and `tableB` at every gain from 0 to 15.

## II.8 Continuous integration

`lean/Mathproofs.lean` now imports `MathProofs.Erdos902.CoverBudget`, `MathProofs.Erdos902.PaleyRepair.PaleyS4` and `MathProofs.Erdos902.PaleyRepair.Main`. The import closure of `Main` contains every other module. The default target `lean_exe mathproofs` imports `Mathproofs`, so CI now builds the whole development. This closes Part I §9.2.

The Actions runs on the branch:

| Run | Commit | Event | Result | Log |
|---|---|---|---|---|
| 48524577575 | `41675ce53` | push | **success** | See below. |
| 48524588516 | `41675ce53` | pull_request | **success** | See below. |
| 48520220460 | `f86b61a91` | push | success | See below. |
| 48513540640 | `70cf05b0d` | push | success | |

The log of run 48520220460 shows:

- `Build completed successfully (18314 jobs).`;
- a `Built MathProofs.Erdos902.PaleyRepair.<M>` line for every PaleyRepair module except `Kernel`, which was replayed (see below);
- the axiom lines `'PaleyRepair.headline' depends on axioms: [propext, Classical.choice, Quot.sound]`, the same lines for `no_repair_fin66` and `holes_card`, and CoverBudget's three lines.

In that run, `CoverBudget` and `PaleyRepair.Kernel` appear as `Replayed`: Lake restored them from its cache. Both were unchanged since `70cf05b0d`, and run 48513540640 had built them (`Built MathProofs.Erdos902.CoverBudget`, `Built MathProofs.Erdos902.PaleyRepair.Kernel`).

**Lake warnings.** Under Lake, these files get one kind of warning and no other. For each direct `import Mathlib.…` in a file that is not a `module`, Lake prints the advisory "imports `…` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of the file".

- Our files get 15 such lines, in `Statement`, `Kernel`, `Symmetry`, `Trie`, `Relaxation`, `Search` and `Main`.
- The whole repository build prints 368 of them: none of the repository's `.lean` files uses `module`, and 95 of them import Mathlib directly.
- Adopting the module system would be a repository-wide change and is outside this lane.
- The direct `lean` builds of §II.3 do not print these advisories, because Lake emits them, not the compiler.

**Runs on `41675ce53`.** This commit differs from `f86b61a91` only in documentation, the paper and the catalogue, a docstring correction in `Statement.lean`, and moving the three-line import block within `lean/Mathproofs.lean` (§II.11). Both of its runs succeeded.

- Push run 48524577575 (10:24:01Z to 10:47:28Z) built the branch head. Its log shows `Build completed successfully (18314 jobs).` and a `Built` line for each of the 15 modules, none replayed, and for `Mathproofs` and `Main`. It prints the same axiom lines as run 48520220460.
- Pull-request run 48524588516 (10:24:04Z to 10:42:32Z) checked out `refs/remotes/pull/301/merge`, the merge of this commit into master. Its log shows `Build completed successfully (18368 jobs).`, a `Built` line for each of the 15 modules, and the same `headline` axiom line. The merged tree therefore builds as well.
- In neither log do these files get any warning other than the module-system advisories above.

A last commit records these runs in this section and changes only this file. Its CI result is on the PR checks.

## II.9 Untrusted generators

All three scripts are in `preprints/erdos-902-paley67-repair/`. None of them is trusted: the kernel re-checks everything they print.

| Script | SHA-256 | Purpose | Reproduced output |
|---|---|---|---|
| `lean_literals.py` | `d40a2784b691279ca75ab98c8584279ae3c62a39df102a0319145d4bcc99eb0e` | prints `sqMask`, `maskA`, `inMaskT`, `inMaskP` and `holeLists` | All five equal the literals in `Model.lean` and `Holes.lean`. |
| `lean_cert_search.cc` | `0bf0b4afe9ea42d352db11d76de258e4973b3b79d13cd10ee3b4462239e9663e` | depth-first search for the 18 certificates, with the same semantics as `checkCert` | `g++ -std=c++20 -O3`, then run. Every seed gives `nodes 47 cuts 46 branches 1 depth 1`; the last stdout line is `TOTAL nodes 846`. The stderr `CERT` lines (sha256 `8e9a4f42d404c3a6911fd99c8f3b53ab637ddb83848dfa1cfa356925918cb1e3`) are identical to the ones used for `Certificates.lean`. |
| `lean_certs.py` | `4ddbf6acf66173ddec4528afbd49dbd4af13dbbf263ffb031fb74fc7fb74888b` | re-checks the certificates with an independent Python model of `checkCert`, then prints the Lean literals | Prints `python re-check: A True B 17 / 17`. Its negative controls behave as expected: a truncated certificate is rejected, and so is a perturbed first cut (`passes? False`). The emitted literal block is byte-identical to the block in `Certificates.lean`. |

## II.10 Paper

`preprints/erdos-902-paley67-repair/paper.tex` was rewritten so that it states exactly what Lean proves.

- **Title.** *A Formally Verified Twenty-Reversal Obstruction for Vertex-Deleted Paley 67*, dated December 10, 2026.
- **Theorem 1.1.** The headline, stated unconditionally, with the Lean theorem `PaleyRepair.headline`.
- **§2.** The Lean statement verbatim, with the fidelity argument from §II.1 and the trusted base.
- **§§3–8.** The proof. Each lemma is labelled with its Lean name, and the 18 certificates are listed in Table 2.
- **§9.** The verification record: modules, build, axioms, scan, `leanchecker`, negative controls and CI.
- **§10.** Scope: what is not claimed.
- **Earlier version.** A paragraph says that the December 9 version was conditional on C1–C3. It also says the original replay (`replay.sh`, 19 seeds) is kept as independent evidence that the proof does not use.

**Build.** The command was run from the worktree root and exited **0**:

```sh
SOURCE_DATE_EPOCH=1796774400 \
  /home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic \
  --only-cached --untrusted preprints/erdos-902-paley67-repair/paper.tex
```

```text
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.out" changed ...
note: Running xdvipdfmx ...
note: Writing `preprints/erdos-902-paley67-repair/paper.pdf` (110.20703125 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
```

- **Engine.** Tectonic 0.17.0 in offline mode (`--only-cached`). Nothing was installed or downloaded. The source is pure ASCII (`grep -nP '[^\x00-\x7F]'` exit 1).
- **Only output.** The folder listing before and after the build is identical (`diff` exit 0); only `paper.pdf` was rewritten.
- **TeX log.** A diagnostic build in the scratchpad used `--keep-logs` and exited 0. `grep -nE 'Warning|Overfull|Underfull|Missing character|undefined|multiply|^! ' paper.log` exited 1: no warnings, no bad boxes, no missing characters and no undefined references.
- **Reproducible.** The official and diagnostic PDFs are byte-identical (`cmp` exit 0).
- **SHA-256.**
  - `paper.tex`: `21b499fd9fc245bcc6ce8982675a780191b36209fcd31c3653adadf31dba365c`
  - `paper.pdf`: `e939df7ccf8d8d42a6c1db042cb7af020fc86e99d4dc0fb912dd274c5bb19312`
- **`pdfinfo`.** Title "A Formally Verified Twenty-Reversal Obstruction for Vertex-Deleted Paley 67", Author "Derek Blair", Creator "LaTeX with hyperref", Producer "xdvipdfmx (0.1)", Pages 10, Encrypted no, Page size 612 x 792 pts (letter), File size 112852 bytes, PDF version 1.5.
- **`pdffonts`.** 21 fonts, all embedded and subset: Latin Modern and MSBM10, Type 1C.
- **Visual check.** All 10 pages were rendered with `pdftoppm` and inspected. After the last two text corrections, the changed pages 2 and 9 were rendered and inspected again; page boundaries did not move. This covered text, mathematics, the Lean listing, the three tables and the references. There are no missing glyphs, clipping, overlaps or blank pages, and `pdftotext` shows no `??`.
- **Fixes during drafting.**
  - `\dotminus` is not in the cached amssymb, so it is defined locally.
  - A long theorem header with Lean names overflowed by 6 pt; the names were moved into the proof.
  - `\path` in a caption, which is a moving argument, broke the build; it became `\texttt`.
- **Replay unaffected.** `sh replay.sh` was rerun in the preprint folder after these changes, under a 2 GB cap. It exited **0** in 4.45 s. All six `SHA256SUMS` entries were `OK`, and it printed `Exact replay verified: 19 forced repair seeds closed at budget 20.`

## II.11 Catalogue, docs and import placement

**`lean/Mathproofs.lean`.** The three imports sit in their own commented block just before `import Mathproofs.JacobiStirling`. Master has since appended `import Mathproofs.MatrixExponent` at the end of the file. The test merge `git merge-tree --write-tree origin/master <candidate commit>` exits 0, a clean merge. With the block at the end of the file, as in `f86b61a91`, it exited 1 with a content conflict in this file.

**`CONTENTS.md`.** The entry moved out of the PR-added "Computed research notes" section, now removed. It is now the last bullet of "Additional preprints", with the tag changed from **[COMPUTED]** to **[PROVED]**. It links the PDF, the source, `PaleyRepair/Main.lean` and the scope doc.

**`lean/docs/erdos-902-paley67-repair.md`.** Rewritten: status **[PROVED]**, a proof map and the scope.

**Not changed:**

- `PROOF.md` and the other files pinned by `SHA256SUMS`. `PROOF.md` still says it "is not a Lean proof"; that remains true of its computer-assisted argument, and the Lean proof is a separate artifact.
- `lean/formalization.yaml`. Its `main_results` entries carry comparator configurations, and its module-count comment (97) is already stale on master, which has 130 default-target modules (this branch has 118). Registering `PaleyRepair.headline` there is left to the catalogue owner.
- The PR body, which still says "No Lean formalization". It was left alone: the brief says not to comment on the PR, and an edit to the body was not requested.

## II.12 Files changed by this lane

- **Lean, added:** `PaleyRepair/{Statement,Kernel,Model,Transport,PaleyS4,Holes,Symmetry,Trie,Cover,Profile,Relaxation,Search,Certificates,Main}.lean`.
- **Lean, unchanged:** `CoverBudget.lean`.
- **Lean, modified:** `lean/Mathproofs.lean` (imports).
- **Generators:** `preprints/erdos-902-paley67-repair/{lean_literals.py,lean_cert_search.cc,lean_certs.py}`.
- **Documents:** `VERIFY-301.md` (this Part II plus the verdict history), `preprints/erdos-902-paley67-repair/paper.{tex,pdf}`, `lean/docs/erdos-902-paley67-repair.md`, `CONTENTS.md`.
- **Scratch only, not committed:** the build logs, `AuditFormalize301.lean`, `NegControls.lean` and the diagnostic paper build. Their recorded output is quoted above.

# Part I: original verification `math-verify-301`, 2026-12-09 (FAIL headline; kept unchanged)

Verification lane `math-verify-301` (nibbles), batch 13, 2026-12-09.

- **PR:** derekblair/math-proofs#301 (draft), branch `peter/erdos902-paley67-repair-20261204`
- **Head verified:** `99991fe2fd14526c7ba9a138f1bd3ef304dfb133` (`git ls-remote` on the branch returned this SHA)
- **Base:** `master`; `origin/master` was `c0fdf5bff1bda72e0f385f5db6f5f50fc9933191` at fetch time; merge base `4d1c100a70299b6366216f0eeb3a2157457daaf5`
- **Toolchain pin:** `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`; binary reports `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`

## Verdict: FAIL headline (the bar is not met)

The bar is "Lean proof verified + paper PDF made". The PR's only Lean file, `lean/MathProofs/Erdos902/CoverBudget.lean`, is sound:

- It builds fresh at the repository pin with exit 0 and no warnings.
- It contains no `sorry`, `admit`, `native_decide` or `axiom`.
- All six theorems depend on `propext` and `Quot.sound` at most. `tab_checks` uses no axioms at all.
- It passes a `leanchecker` kernel replay, including a `--fresh` replay of its whole import closure.

However, it proves only **one arithmetic step** of the argument. Take any finite list of (cost, cover) pairs drawn from a literal 32-entry table of numbers. If the costs sum to at most 20, the covers sum to less than 330.

No Lean statement mentions tournaments, the Paley tournament, property S4, arc reversals or the 330 holes. The headline, that no set of at most 20 arc reversals makes vertex-deleted Paley 67 into an S4 tournament, is **not formalized**. It rests on two things outside Lean:

- external Python/C++ computations, which this lane replayed but did not formally verify;
- a prose reduction, which this lane read and checked but which is not machine-checked.

The PR does not hide this. `PROOF.md` says "It is not a Lean proof". `lean/docs/erdos-902-paley67-repair.md` says the table extraction, symmetry reduction and residual searches are "not established by Lean". So the PR does not overclaim; the gap is measured against this lane's bar.

- **Statement fidelity:** **FAIL headline** (§2). The Lean component is a faithful formalization of the knapsack step only.
- **Supplementary evidence (not Lean):**
  - The PR's exact replay reproduces both committed logs byte for byte.
  - An ASan/UBSan build of the residual search gives byte-identical output with no sanitizer report.
  - An independent recomputation, written by this lane and sharing no code with the PR, confirms: Paley 67 has S4; the deletion leaves exactly 330 holes, all inside A; the symmetry claims hold; the Lean tables equal the true per-centre profiles at gains 0–15; and the 15-gain knapsack maximum is 318.
- **Paper: made.** `preprints/erdos-902-paley67-repair/paper.pdf` has 8 pages and is built from `paper.tex` in the same folder; see §8. It states the headline only as Theorem 1.1, conditional on Computations C1–C3. The only formally verified content it claims is the Lean lemma (its Theorems 4.1 and 4.2).

## 1. Headline claims made by the PR (exact quotes)

1. PR title: "Erdős #902: no 20-flip repair of vertex-deleted Paley 67".
2. PR body, Scope: "A vertex deletion from Paley 67 cannot be repaired to have Schütte's S4 property with 20 or fewer arc reversals. This is a local result around one seed, not a determination of f(4) or an exclusion of all 66-vertex tournaments."
3. `preprints/erdos-902-paley67-repair/PROOF.md`: "For every vertex of the Paley tournament on 67 vertices, the induced tournament left by deleting that vertex has edge-flip distance at least **21** from any 66-vertex tournament with Schütte's property S4."
4. `CONTENTS.md`: "**[COMPUTED]** no repair by at most 20 arc reversals around this seed; the global order-66 question is open."
5. Lean component, as claimed in `PROOF.md` §"Lean-checked arithmetic component": "checks the numerical envelope for both truncated per-center tables and proves that total cost at most 20 cannot cover 330 holes under that envelope."
6. The same, as claimed in `lean/docs/erdos-902-paley67-repair.md`: "verifies the two numerical coverage tables against a common envelope, and proves that the envelope at total budget 20 cannot cover 330 obligations."

The headline (claims 1–4) is a statement about tournaments: every set F of at most 20 arc reversals in P₆₇ − v leaves a tournament without property S4. Claims 5–6 describe the Lean scope.

## 2. Statement fidelity

Elaborated statements, recorded from the audit driver (§5):

```text
PaleyRepair.no_cover330 : ∀ (L : List PaleyRepair.Entry),
  (∀ (x : PaleyRepair.Entry), x ∈ L → PaleyRepair.Envelope x) →
    PaleyRepair.totalCost L ≤ 20 → PaleyRepair.totalCover L < 330
PaleyRepair.no_cover330_from_table : ∀ (L : List PaleyRepair.Entry),
  (∀ (x : PaleyRepair.Entry), x ∈ L → x ∈ PaleyRepair.tab) →
    PaleyRepair.totalCost L ≤ 20 → PaleyRepair.totalCover L < 330
def PaleyRepair.Envelope : PaleyRepair.Entry → Prop :=
fun x => x.snd ≤ 14 * x.fst + 46 ∧ (x.fst ≤ 10 → x.snd ≤ 14 * x.fst)
def PaleyRepair.tableA : List Nat :=
[0, 12, 25, 37, 49, 61, 75, 89, 104, 120, 139, 158, 179, 203, 228, 256]
def PaleyRepair.tableB : List Nat :=
[0, 11, 20, 30, 42, 55, 68, 84, 99, 116, 134, 156, 178, 202, 228, 256]
```

Here `Entry := Nat × Nat`. `tab` is `tableA` and `tableB`, each paired with its indices 0..15 (32 entries). `totalCost` and `totalCover` sum the first and second components.

| Ingredient of the headline argument | Lean statement | Status |
|---|---|---|
| Headline: every F with \|F\| ≤ 20 leaves P₆₇ − v without S4 | none | **not formalized** |
| P₆₇ has S4; the deletion has exactly 330 holes, all inside A = N⁺(r) | none | external computation (C++/Python) |
| Covering relaxation: holes ≤ Σ_v profile(g_v), with Σ_v g_v ≤ \|F\| | none | prose argument only |
| `tableA`/`tableB` are the true per-centre maxima of P₆₇ − r | none (the tables are literal data in Lean) | external computation (Python) |
| Symmetry: the 33 residue multipliers about r are automorphisms, transitive on A and on B | none | external computation and prose |
| Knapsack step: if every g_v ≤ 15 and Σ g_v ≤ 20, then coverage < 330 | `no_cover330_from_table` (via `no_cover330`, `tab_checks`, `envelope_of_table`) | **formalized, faithful** |
| The case "some centre gains ≥ 16" reduces to 19 seeds | none | prose argument only |
| All 19 residual searches close at budget 20 | none | external computation (C++) |

**Knapsack step.** The Lean statement is faithful and somewhat more general than needed. It allows any number of entries and any mix of A-rows and B-rows. In particular it covers every allocation of gains g_v ≤ 15 to the 33 + 33 centres. It therefore implies the Python check `trunc(15,20)` (`max(D) < 330`). The Lean proof's arithmetic gives totalCover ≤ 14·20 + 46·1 = 326. The sharper maximum 318 comes from Python and from this lane's independent recomputation; it is not Lean-checked.

**Classification: FAIL headline.** The Lean theorems are not a weaker form of the headline. They are one numerical lemma used inside a computer-assisted argument. The remaining steps listed above are external computation or prose.

## 3. Fresh build (repository pin, empty output directory)

The module imports only `Std`, which ships with the toolchain, so no Mathlib packages are involved. The worktree had no `lean/.lake`. The module was compiled directly with the pinned `lean` binary (`.olean` and `.ilean`) into a freshly created, empty output directory. The `MathProofs` `lean_lib` in `lean/lakefile.lean` declares no extra Lean options.

Command (cwd `lean/`; `TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0`; `$V/out` contained 0 files beforehand):

```sh
env LEAN_PATH="$TC/lib/lean" "$TC/bin/lean" -R . \
  -o "$V/out/MathProofs/Erdos902/CoverBudget.olean" \
  -i "$V/out/MathProofs/Erdos902/CoverBudget.ilean" \
  MathProofs/Erdos902/CoverBudget.lean
```

Source `sha256 96637fe0f532ea3c8a712bdecca5ce27d9207598af99eac8f77cdd6500783fa0`. Complete log, exit **0**. The only output is the file's own `#print axioms` lines; there are no warnings.

```text
'PaleyRepair.no_cover330' depends on axioms: [propext, Quot.sound]
'PaleyRepair.tab_checks' does not depend on any axioms
'PaleyRepair.no_cover330_from_table' depends on axioms: [propext, Quot.sound]

real	0m1.342s
user	0m0.489s
sys	0m0.341s
start=2026-12-10T07:31:30Z end=2026-12-10T07:31:31Z exit=0
```

A strict rebuild used `--trust=0 -DwarningAsError=true` into a second empty directory. It also exited **0** with the same three lines. The two `.olean` files are byte-identical (`cmp` exit 0; both `sha256 e04d1e1191ebaa912db0dd2f2b22641b0b2bb0159feaf0f4106e53fc5351157b`).

## 4. Source scan (forbidden constructs)

Changed Lean files: `git diff --name-only --diff-filter=AMR origin/master...HEAD -- '*.lean'` lists only `lean/MathProofs/Erdos902/CoverBudget.lean`. Recorded commands and exits (grep exit 1 = no match):

```text
$ grep -nwE sorry|admit|native_decide|sorryAx lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
$ grep -niE sorry|admit|native lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
$ grep -nE ^\s*((private|protected|noncomputable|unsafe|partial)\s+)*(axiom|opaque)\b lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
$ grep -nE unsafe|implemented_by|extern|ofReduceBool|trustCompiler|decide\s*\+kernel|Lean\.Elab lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
$ grep -n set_option lean/MathProofs/Erdos902/CoverBudget.lean
exit=1 (1 = no match)
```

**Result:** zero `sorry`, `admit`, `native_decide` or `axiom`/`opaque` declarations, and no `set_option`. The single `decide` (`tab_checks`) is ordinary kernel `decide`.

## 5. Axiom audit (every theorem in the module)

The audit driver `Audit301.lean` is reproduced in Appendix A. It imports the freshly built olean (`LEAN_PATH=$TC/lib/lean:$V/out`). Exit **0**. Recorded output:

```text
'PaleyRepair.count_bound' depends on axioms: [propext, Quot.sound]
'PaleyRepair.cover_bound' depends on axioms: [propext, Quot.sound]
'PaleyRepair.no_cover330' depends on axioms: [propext, Quot.sound]
'PaleyRepair.tab_checks' does not depend on any axioms
'PaleyRepair.envelope_of_table' depends on axioms: [propext, Quot.sound]
'PaleyRepair.no_cover330_from_table' depends on axioms: [propext, Quot.sound]
```

All are within the standard set {`propext`, `Classical.choice`, `Quot.sound`}. The driver also evaluated `PaleyRepair.tab`: 32 entries, (0,0), (1,12), …, (15,256) from `tableA`, then (0,0), (1,11), …, (15,256) from `tableB`.

## 6. Independent kernel replay

`leanchecker` comes from the pinned toolchain. It ran under `systemd-run --user --scope -p MemoryMax=4G`:

| Run | Result |
|---|---|
| `leanchecker MathProofs.Erdos902.CoverBudget` | exit **0** (0.5 s) |
| Negative control `leanchecker MathProofs.Erdos902.NoSuchModule` | `uncaught exception: Could not find any oleans for: MathProofs.Erdos902.NoSuchModule`, exit 1 |
| `leanchecker --fresh MathProofs.Erdos902.CoverBudget` (re-checks every constant of `Init`, `Std` and the module from scratch) | exit **0** (1 m 9.9 s) |

## 7. External computation (supplementary; not Lean)

This section is evidence about the computer-assisted parts. None of it is formal verification.

1. **PR replay.** In `preprints/erdos-902-paley67-repair/`, `sh replay.sh` ran under a 2 GB memory cap and exited **0** in 4.4 s. All six `SHA256SUMS` entries returned `OK`. `cmp` matched `COVER-EXACT.log` and `STAR20-FAST.log` byte for byte. Final line: `Exact replay verified: 19 forced repair seeds closed at budget 20.`
2. **Sanitizer replay.** `g++ -std=c++20 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all forced_star_exact_fast.cc`, run as `20 550000`, exited 0 with 0 bytes of stderr. Its stdout is byte-identical to the committed `STAR20-FAST.log` (`cmp` exit 0), and has 19 seed lines ending `capped 0 witness 0`.
3. **Search statistics** (from that log): 19 seeds; 654,187 search nodes in total; at most 44,213 nodes per seed, against a 550,000 cap; one complete 4-set scan. Every seed's five-dominator lower bound is 4. The 17-reversal seed is therefore closed at its root (remaining budget 3).
4. **Independent recomputation.** This lane wrote its own script (Appendix B, `sha256 3b4d0ddf…bec0`), run with `python3 -I`, exit 0. It enumerates holes over all 720,720 4-sets of the 66 vertices, checks the multipliers arc by arc, and computes the profiles by brute force over all subsets. Recorded output:

   ```text
   {"paley67_S4": true, "holes_all_4sets_of_66": 330, "holes_all_inside_A": true, "A_size": 33, "B_size": 33, "multipliers_automorphisms_fix_r_preserve_A_B_holes": true, "multiplier_orbit_of_minA_is_A": true, "multiplier_orbit_of_minB_is_B": true, "centre_A": 0, "missing_wins_A": 16, "profile_A": [0, 12, 25, 37, 49, 61, 75, 89, 104, 120, 139, 158, 179, 203, 228, 256, 290], "centre_B": 1, "missing_wins_B": 17, "profile_B": [0, 11, 20, 30, 42, 55, 68, 84, 99, 116, 134, 156, 178, 202, 228, 256, 290, 330], "lean_tableA_equals_profile_A_0_to_15": true, "lean_tableB_equals_profile_B_0_to_15": true, "knapsack_gain_le_15_budget_le_20_max": 318, "knapsack_by_total_budget": [0, 12, 25, 37, 50, 62, 75, 89, 104, 120, 139, 158, 179, 203, 228, 256, 268, 281, 293, 306, 318]}
   ```

   So the literal tables in the Lean file are the correct inputs for the knapsack step. This lane did **not** reimplement the residual search; it only replayed it, read it, and ran it under sanitizers.
5. **Code reading.** This lane read `forced_star_exact_fast.cc` and `cover_bound_extended.py`. The branching is complete: every legal completion F′ ⊇ F, with \|F′\| ≤ 20, lies under some branch. Memoization records only fully refuted flip sets, and never when the run was capped. The 48-hole prioritization falls back to a full scan before declaring success. The five-dominator cut is sound: in an S4 tournament every triple has at least five common dominators, and distinct new dominators need disjoint reversals. No defect was found. This is a reading, not a proof.

## 8. Paper

### Location (mirror rule)

The paper is filed at **`preprints/erdos-902-paley67-repair/paper.tex`** and **`preprints/erdos-902-paley67-repair/paper.pdf`**. It is not in the worktree root. This follows the existing `preprints/<slug>/paper.tex` + `paper.pdf` layout (for example `preprints/a186424/`, `preprints/c042-a191579/` and `preprints/c064-a115861/`).

The PR's own folder already holds a Markdown manuscript, `PROOF.md`, but no paper. The new `paper.tex` completes that manuscript into a typeset preprint rather than duplicating it. `PROOF.md` itself is untouched, because `SHA256SUMS` pins it and `replay.sh` checks it. No new top-level structure was created, and `CONTENTS.md` was not edited: the PR's own catalogue entry already links to the folder that now contains the paper.

### What the paper claims

- **Title:** *A Computer-Assisted Twenty-Reversal Obstruction for Vertex-Deleted Paley 67, with a Kernel-Checked Coverage-Budget Lemma*.
- **Theorem 1.1 (conditional):** the headline, stated only under the explicit hypothesis that Computations C1–C3 are correct. C1 is S4 of P₆₇ and the 330 holes; C2 is the profiles; C3 is the 19 residual searches.
- **Theorems 4.1 and 4.2:** the Lean statements `no_cover330_from_table` and `no_cover330`. The paper says they concern the literal numbers, and that identifying those numbers with the true profiles is Computation C2, outside Lean.
- **Status tables:** Table 3 and §9 ("Scope") say that the formally verified content is exactly Theorems 4.1 and 4.2. They also say what is not claimed: no general order-66 exclusion, no bound on f(4), no larger radius, no priority.
- **Proof outline:** the covering relaxation, symmetry, the 19 seeds, the five-dominator triple cut, branching completeness and memoization soundness. The paper gives human-checked proofs of these.

### Build

| Item | Value |
|---|---|
| Engine | Tectonic 0.17.0 at `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`, as used by the sibling lanes |
| Mode | offline (`--only-cached`, existing cache `~/.cache/tectonic`); nothing installed or downloaded |
| Source | pure ASCII (`grep -nP '[^\x00-\x7F]'` exit 1); packages limited to those already cached |

Command, run from the worktree root, **exit 0**:

```sh
SOURCE_DATE_EPOCH=1796774400 \
  /home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic \
  --only-cached --untrusted preprints/erdos-902-paley67-repair/paper.tex
```

```text
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.aux" changed ...
note: Running xdvipdfmx ...
note: Writing `preprints/erdos-902-paley67-repair/paper.pdf` (100.982421875 KiB)
note: Skipped writing 2 intermediate files (use --keep-intermediates to keep them)
```

- **Only output:** the folder listing before and after the build differs by `> paper.pdf` alone.
- **TeX log:** a diagnostic build in the scratchpad used `--keep-logs`. `grep -nE 'Warning|Overfull|Underfull|Missing character|undefined|multiply' paper.log` exited 1: no warnings, no overfull or underfull boxes, no missing characters, no undefined references.
- **Reproducible:** the official PDF and the diagnostic PDF are byte-identical (`cmp` exit 0).
- **SHA-256:**
  - `paper.tex` `a95780ea8153fbfd73063cace39515c051512128b4a771980d1e26a8b0dfd01a`
  - `paper.pdf` `56820d6dcc7efb52cc1252e7e6b47c9dcf54c1b4d318dd91f9c9a1366d679761`
- **`pdfinfo`:** Title "A Computer-Assisted Twenty-Reversal Obstruction for Vertex-Deleted Paley 67", Author "Derek Blair", Creator "LaTeX with hyperref", Producer "xdvipdfmx (0.1)", Pages 8, Encrypted no, Page size 612 x 792 pts (letter), File size 103406 bytes, PDF version 1.5.
- **`pdffonts`:** 22 fonts, all embedded and subset (Latin Modern and MSBM10, Type 1C).

### Visual check

All 8 pages of the committed PDF were rendered with `pdftoppm` (100–110 dpi) and inspected one by one. Text, mathematics, the three tables, the typewriter Lean and command blocks, and the references all render. There are no missing glyphs, clipping, overlaps or blank pages. `pdftotext` shows no `??` (unresolved references). Its only `?` is the question in the introduction.

Earlier drafts had several defects, all fixed before the final build:

- three overfull boxes (long tuples, paths and a command);
- `--` collapsing to one dash in typewriter;
- lost code indentation;
- curly quotes in the axiom lines.

### Replay unaffected

After `paper.tex` and `paper.pdf` were added, `sh replay.sh` was rerun in the preprint folder. It exited 0 with the same seven lines, ending `Exact replay verified: 19 forced repair seeds closed at budget 20.`

## 9. Discrepancies and observations

1. **Toolchain.** `PROOF.md` and `lean/docs/erdos-902-paley67-repair.md` cite a "local Lean 4.34.1" audit (`LEAN-COVER.log`). The repository pin is v4.35.0. This lane's v4.35.0 build prints the same three axiom lines that `LEAN-COVER.log` records.
2. **CI does not build this module.** Actions run 47412817268 (pull_request, head `99991fe`) passed with `Build completed successfully (18284 jobs).` Its log has 0 occurrences of `CoverBudget`. The default target is `lean_exe mathproofs`, rooted at `Main` → `import Mathproofs`, and nothing imports the module. The green check is therefore no evidence for this file. The lakefile's `lean_lib MathProofs` has ``globs := #[.submodules `MathProofs]``, so an explicit `lake build MathProofs` should cover it; this lane did not run that command.
3. **Stale PR body.** The PR body's "Not verified: No Lean formalization" predates commit `99991fe`, which added the arithmetic Lean lemma. It remains true of the headline.
4. **Layout.** The module lives in the legacy `MathProofs` library (`lean/MathProofs/Erdos902/`; the lakefile comment says "Post-scope Seam B / Seam C libraries preserved"). The main `lean/Mathproofs/<Area>/` tree is not used. This does not break the build; it is noted for the catalogue.
5. `cover_bound_extended.py` enumerates holes only among 4-subsets of A, which relies on Paley 67 having S4. The C++ program, and this lane's script, count the 330 holes over all 4-sets of the 66 vertices instead. The second JSON line of `COVER-EXACT.log` (`truncated_budget_upper_coverage_0_to_19`, `forced_center`, `required_targets`) is not used by the final argument.

## 10. What would close the headline gap

A Lean proof would need the following. This lane attempted none of it.

- Definitions of tournaments on `Fin 66`/`Fin 67`, of property S4, of the Paley tournament and of arc-reversal sets.
- Kernel-checkable certificates, without `native_decide`, for:
  - S4 of P₆₇ and the 330 holes;
  - the two profile tables;
  - the 19 residual refutations (654,187 nodes).
- Formal proofs of the covering relaxation, the symmetry reduction and the five-dominator lemma.

## 11. Files

- **PR files (12, all read):** `CONTENTS.md` (M), `lean/MathProofs/Erdos902/CoverBudget.lean` (A), `lean/docs/erdos-902-paley67-repair.md` (A), and in `preprints/erdos-902-paley67-repair/`: `COVER-EXACT.log`, `LEAN-COVER.log`, `PROOF.md`, `ROOT-COLD.log`, `SHA256SUMS`, `STAR20-FAST.log`, `cover_bound_extended.py`, `forced_star_exact_fast.cc`, `replay.sh` (all A).
- **Added by this lane:** `VERIFY-301.md` (worktree root, per the brief), `preprints/erdos-902-paley67-repair/paper.tex` and `preprints/erdos-902-paley67-repair/paper.pdf` (per the mirror rule; see §8).
- **Proof sources:** unchanged. No Lean, Python, C++, log, checksum or catalogue file was edited. `PROOF.md` is left byte-identical because `SHA256SUMS` pins it and `replay.sh` checks it.
- Scratch logs from this run are not committed. Their recorded output is quoted above.

## Appendix A: `Audit301.lean` (sha256 `91eea49a37d138f3c558a1432af20f11277c60991f331387d5571fdc7313f26d`)

```lean
import MathProofs.Erdos902.CoverBudget
set_option pp.proofs false
-- Elaborated statements of every theorem in the module
#check @PaleyRepair.count_bound
#check @PaleyRepair.cover_bound
#check @PaleyRepair.no_cover330
#check @PaleyRepair.tab_checks
#check @PaleyRepair.envelope_of_table
#check @PaleyRepair.no_cover330_from_table
-- Definitions the statements depend on
#print PaleyRepair.Envelope
#print PaleyRepair.tableA
#print PaleyRepair.tableB
#print PaleyRepair.indexed
#print PaleyRepair.tab
#eval PaleyRepair.tab
#eval PaleyRepair.tab.length
-- Axiom audit for every theorem in the module
#print axioms PaleyRepair.count_bound
#print axioms PaleyRepair.cover_bound
#print axioms PaleyRepair.no_cover330
#print axioms PaleyRepair.tab_checks
#print axioms PaleyRepair.envelope_of_table
#print axioms PaleyRepair.no_cover330_from_table
```

## Appendix B: independent recomputation script

<details><summary><code>independent_tables.py</code> (sha256 <code>3b4d0ddf4edb0a821737d86e7f73c22c2cb8a91e1541096a3412de6688edbec0</code>)</summary>

```python
# Independent recomputation (verify lane #301) of the finite inputs behind
# PaleyRepair.tab. It shares no code with cover_bound_extended.py: holes are
# enumerated over all 4-subsets of the 66 vertices, the multiplier symmetry is
# checked arc by arc, and the profiles are found by brute force over subsets.
import itertools, json

p, r = 67, 66
QR = {(x * x) % p for x in range(1, p)}
assert len(QR) == 33 and (p - 1) not in QR          # -1 is a non-residue: a tournament

def beats(i, j):                                     # arc i -> j
    return (j - i) % p in QR

# dom[j] = bitmask of vertices beating j (vertices 0..66)
dom = [sum(1 << i for i in range(p) if i != j and beats(i, j)) for j in range(p)]

# (1) Paley 67 has property S4: every 4-set has a common dominator.
s4 = all(dom[a] & dom[b] & dom[c] & dom[d]
         for a, b, c, d in itertools.combinations(range(p), 4))

# (2) Delete r; holes = undominated 4-sets of the remaining 66-vertex tournament.
V = [v for v in range(p) if v != r]
keep = sum(1 << v for v in V)
dom66 = {j: dom[j] & keep for j in V}
holes = [q for q in itertools.combinations(V, 4)
         if not (dom66[q[0]] & dom66[q[1]] & dom66[q[2]] & dom66[q[3]])]
A = {v for v in V if beats(r, v)}                    # out-neighbours of r
B = set(V) - A
holes_in_A = all(set(q) <= A for q in holes)

# (3) Multipliers y -> r + s(y - r), s in QR: arc-preserving maps fixing r,
#     preserving A, B and the hole set, transitive on A and on B.
def mult(s):
    return {y: (r + s * (y - r)) % p for y in range(p)}
hole_set = set(holes)
sym_ok = True
for s in QR:
    f = mult(s)
    sym_ok &= f[r] == r
    sym_ok &= all(beats(f[i], f[j]) == beats(i, j) for i in range(p) for j in range(p) if i != j)
    sym_ok &= {f[v] for v in A} == A and {f[v] for v in B} == B
    sym_ok &= {tuple(sorted(f[x] for x in q)) for q in holes} == hole_set
orbit_A = {mult(s)[min(A)] for s in QR}
orbit_B = {mult(s)[min(B)] for s in QR}

# (4) Profile of a centre v: prof[k] = max over k-sets S of v's missing wins
#     into A of #{holes q : v not in q, every member of q not beaten by v lies in S}.
def profile(v):
    L = sorted(a for a in A if a != v and beats(a, v))
    pos = {a: i for i, a in enumerate(L)}
    masks = []
    for q in holes:
        if v in q:
            continue
        m = sum(1 << pos[a] for a in q if beats(a, v))
        assert m != 0                                # v does not dominate a hole
        masks.append(m)
    prof = [0] * (len(L) + 1)
    for S in range(1 << len(L)):                     # brute force over all subsets
        c = sum(1 for m in masks if m & ~S == 0)
        k = bin(S).count("1")
        if c > prof[k]:
            prof[k] = c
    return L, prof

LA, profA = profile(min(A))
LB, profB = profile(min(B))

# (5) Knapsack over all 66 centres, each gaining at most 15, total gains <= 20.
def knap(cap_gain, budget):
    best = [0] + [-1] * budget
    for prof in [profA] * 33 + [profB] * 33:
        nxt = [-1] * (budget + 1)
        for used, val in enumerate(best):
            if val < 0:
                continue
            for g in range(min(cap_gain, len(prof) - 1) + 1):
                if used + g <= budget:
                    nxt[used + g] = max(nxt[used + g], val + prof[g])
        best = nxt
    return best

D15 = knap(15, 20)
leanA = [0, 12, 25, 37, 49, 61, 75, 89, 104, 120, 139, 158, 179, 203, 228, 256]
leanB = [0, 11, 20, 30, 42, 55, 68, 84, 99, 116, 134, 156, 178, 202, 228, 256]
print(json.dumps({
    "paley67_S4": s4,
    "holes_all_4sets_of_66": len(holes),
    "holes_all_inside_A": holes_in_A,
    "A_size": len(A), "B_size": len(B),
    "multipliers_automorphisms_fix_r_preserve_A_B_holes": bool(sym_ok),
    "multiplier_orbit_of_minA_is_A": orbit_A == A,
    "multiplier_orbit_of_minB_is_B": orbit_B == B,
    "centre_A": min(A), "missing_wins_A": len(LA), "profile_A": profA,
    "centre_B": min(B), "missing_wins_B": len(LB), "profile_B": profB,
    "lean_tableA_equals_profile_A_0_to_15": profA[:16] == leanA,
    "lean_tableB_equals_profile_B_0_to_15": profB[:16] == leanB,
    "knapsack_gain_le_15_budget_le_20_max": max(D15),
    "knapsack_by_total_budget": D15,
}))
```

</details>

# Appendices to Part II

## Appendix C: `AuditFormalize301.lean`

```lean
import MathProofs.Erdos902.PaleyRepair.Main
import MathProofs.Erdos902.PaleyRepair.PaleyS4
set_option pp.proofs false
-- The headline statement, as elaborated
#print PaleyRepair.Headline
#check @PaleyRepair.headline
-- Axiom audit of the headline and of each step of the proof
#print axioms PaleyRepair.headline
#print axioms PaleyRepair.no_repair_fin66
#print axioms PaleyRepair.pull_shift_paleyDel
#print axioms PaleyRepair.seed_zero
#print axioms PaleyRepair.seed_one
#print axioms PaleyRepair.certA_checks
#print axioms PaleyRepair.seedOkB_all
#print axioms PaleyRepair.checkCert_sound
#print axioms PaleyRepair.cut_sound
#print axioms PaleyRepair.branch_option
#print axioms PaleyRepair.five_dominators
#print axioms PaleyRepair.inv_seedState
#print axioms PaleyRepair.exists_big_gain
#print axioms PaleyRepair.holes_card_le_sum_cov
#print axioms PaleyRepair.sum_card_Gset_le
#print axioms PaleyRepair.profile_bound
#print axioms PaleyRepair.cov_map
#print axioms PaleyRepair.exists_auto
#print axioms PaleyRepair.holes_card
#print axioms PaleyRepair.mem_holes_iff
#print axioms PaleyRepair.subset_A_of_mem_holes
#print axioms PaleyRepair.T_iff_paley
#print axioms PaleyRepair.InA_iff
#print axioms PaleyRepair.paley_isTournament
#print axioms PaleyRepair.paley_hasSchutte4
#print axioms PaleyRepair.no_cover330_from_table
```

## Appendix D: `NegControls.lean`

```lean
import MathProofs.Erdos902.PaleyRepair.Certificates
import MathProofs.Erdos902.PaleyRepair.Profile

/-! Negative controls (scratch, not part of the library): the kernel evaluates each perturbed
check to `false`. -/

namespace PaleyRepair.NegControls
open PaleyRepair

/-- Replace the first cut triple of a branch by `[0, 1, 2]`. -/
def perturbFirst : Cert → Cert
  | .branch Q (_ :: ks) => .branch Q ([0, 1, 2] :: ks)
  | c => c

/-- Drop the last cut of a branch. -/
def dropLastKid : Cert → Cert
  | .branch Q ks => .branch Q ks.dropLast
  | c => c

/-- Append one extra cut to a branch. -/
def extraKid : Cert → Cert
  | .branch Q ks => .branch Q (ks ++ [[0, 2, 35]])
  | c => c

/-- Branch on a different 4-set with the same cuts. -/
def otherQ : Cert → Cert
  | .branch _ ks => .branch [0, 1, 2, 3] ks
  | c => c

theorem bad_first : checkCert (seedState 0 (Mlist 0)) (perturbFirst certA) = false := by
  decide +kernel
theorem bad_drop : checkCert (seedState 0 (Mlist 0)) (dropLastKid certA) = false := by
  decide +kernel
theorem bad_extra : checkCert (seedState 0 (Mlist 0)) (extraKid certA) = false := by
  decide +kernel
theorem bad_otherQ : checkCert (seedState 0 (Mlist 0)) (otherQ certA) = false := by
  decide +kernel
/-- One seed arc fewer (15 arcs into `0`): the certificate no longer checks. -/
theorem bad_seed : checkCert (seedState 0 (Mlist 0).tail) certA = false := by
  decide +kernel
/-- Lowering one (exact) profile entry by one makes the profile check fail. -/
theorem bad_tableA : Trie.checkZ (tableA.set 15 255) 16 (trieAt 0) 0 = false := by
  decide +kernel
theorem bad_tableB : Trie.checkZ (tableB.set 7 83) 17 (trieAt 1) 0 = false := by
  decide +kernel

end PaleyRepair.NegControls

#print axioms PaleyRepair.NegControls.bad_seed
```
