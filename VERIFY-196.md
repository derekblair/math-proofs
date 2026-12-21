# PR #196 · Finding versus counting minimum-jump extensions at bounded Hasse treewidth

**PARTIAL, tranche 3 (21 December 2026 UTC, head `36ebe13ee5`).** The programme is proved correct as a procedure. The four steps of its recurrence preserve the invariant of the tables (`HasseJump.init_correct`, `forgetTab_correct`, `arcStep_correct`, `join_correct`); the table at every position of a schedule of an elimination forest is correct for the arcs introduced in its tree (`store_correct`); and the programme's value on such a schedule of the covers of a finite strict order is the greatest number of bumps of a linear extension (`HasseJump.run_eq_maxBumps`: `run allStates (coversB lt) v0 S = maxBumps (R := lt) univ`). Two modules, 304 declarations, 248 theorems; with the family 57 modules, 6,017 declarations, 4,350 theorems; fresh trust-zero build, audit and kernel replay pass. **Not yet proved:** the bound `b^b 4^b` on the number of states, the running time `2^{O(t log t)} poly(n)` in a cost model, the nonnegative-weight variant, the contraction form of the path-block lemma, and the passage from a tree decomposition to a schedule (no tree decomposition in Lean). See [Tranche 3](#tranche-3-the-correctness-of-the-programme).

**Tranche 2 (head `74c483557f`).** The algorithm half was begun: the objective of the note's preorder dynamic programme is proved (the bump arcs of a dense position map are exactly a feasible selection; every feasible selection is below the bumps of a linear extension; the greatest size of a feasible selection is the greatest number of bumps), two labelings that agree on a bag glue (the join step of the recurrence), and the states and the recurrence of the programme are defined with the bridge between its positions and the elements. Four modules, 340 declarations, 259 theorems (the tranche-2 record below said 319; its per-module counts sum to 259, as its totals require); with the family 55 modules, 5,713 declarations, 4,102 theorems; fresh trust-zero build, audit and kernel replay passed. See [Tranche 2](#tranche-2-the-algorithm-side).

**Tranche 1.** The note's five Lean files pass a fresh trust-zero build and a kernel replay with the three standard axioms only, and its seven Python replays pass with the counts the PR body states. The note's counting direction is now proved end to end in the project library: for every finite strict order, the minimum-jump extensions of its two-level lift are as many as its linear extensions (`HasseJump.minJumpCount_lift`); the lift has height two, a known optimum (one jump fewer than elements) and a unique optimal bump set; its Hasse diagram has treedepth at most twice the original; the lift of a coded poset is computed in polynomial time in every cost model. Hence, in every cost model, counting the minimum-jump extensions of height-two posets in FPT time in the Hasse treedepth makes every problem of W[1] FPT, on the tree machine as well (`HasseJump.fpt_of_w1_of_minJump`, `fpt_of_w1_of_minJump_tree`), with no input besides the counting algorithm. The cost model and W[1] are those of [VERIFY-191.md](VERIFY-191.md) and gain no law. **Written only at the end of tranche 1:** the note's dynamic programme for the jump number and its running time, the width `2t+1` and the forest-modulator structure of the lift, the signed counting of feasible required-bump sets, the clique-width extensions and both ETH lower bounds. The Lean statement is parameterized by the treedepth; the treewidth formulation follows by `tw ≤ td`, a step not in Lean. See [Remaining gaps](#remaining-gaps).

[Paper](preprints/hasse-jump-treewidth/paper.pdf) · [TeX](preprints/hasse-jump-treewidth/paper.tex) · [Lean proof map](lean/docs/hasse-jump.md) · [Theorem](lean/MathProofs/HasseJump/Hardness.lean) · [The lift](lean/MathProofs/HasseJump/PairLift.lean) · [Parsimony](lean/MathProofs/HasseJump/Counting.lean) · [Covers](lean/MathProofs/HasseJump/Covers.lean) · [Treedepth](lean/MathProofs/HasseJump/Treedepth.lean) · [Codes](lean/MathProofs/HasseJump/Codes.lean) · [Bumps and positions](lean/MathProofs/HasseJump/Basic.lean) · [The steps](lean/MathProofs/HasseJump/Steps.lean) · [The schedule](lean/MathProofs/HasseJump/Run.lean) · [Audit](lean/HasseJumpAudit.lean) · [Research note](research/reports/2026-11-29-hasse-jump-treewidth/README.md)

## Statement check of the PR body

| Claim of the PR body | Status | Evidence |
|---|---|---|
| Deterministic $2^{O(t\log(t+2))}\operatorname{poly}(n)$ preorder dynamic programme finds an optimal linear extension for a poset of Hasse treewidth $t$, also with nonnegative binary bump weights | **Partly proved (tranches 2 and 3).** The objective is proved: the bump arcs of a position map are a feasible selection (`HasseJump.selOf_feasible`), every feasible selection is below the bumps of a linear extension (`feasible_realized`), and the greatest size of a feasible selection is the greatest number of bumps (`exists_feasible_of_maxBumps`, `cardRel_le_maxBumps`) — the path-block lemma in its labeling form. Gluing two labelings along a bag is proved (`exists_glue`). The states and the recurrence are defined (`State`, `allStates`, `init`, `forgetTab`, `join`, `arcStep`, `nodeTab`, `run`) with the position–element bridge (`cnt_codeL`, `stateOf_mem_allStates`, `codeL_mono`). The four steps preserve the invariant of the tables (`init_correct`, `forgetTab_correct`, `arcStep_correct`, `join_correct`), the table at every position of a schedule is correct for the arcs of its tree (`store_correct`), and without weights the programme computes the greatest number of bumps on a schedule of an elimination forest of the covers (`run_eq_maxBumps`). **Written only:** the bound `b^b 4^b`, the running time (in a cost model), the nonnegative-weight variant, the contraction form of the path-block lemma; no tree decomposition in Lean, and the programme runs on a schedule, not on a nice tree decomposition. The audit runs the programme on six elimination-forest schedules and proves that each is a schedule to which the theorem applies, so that its values there are the greatest numbers of bumps. | Replay `jump-dp-replay.py`: 2,280 DP objectives against literal enumeration, 70 gadget cases, 76 pair-lift counts — passes. Audit `#eval`: three-chain 2, antichain 0, V 1, three-star 1, diamond 2, four-chain 3. |
| Counting optimal extensions is #W[1]-hard under FPT Turing reductions at height two | **Proved**, in every cost model, with W[1] of #191; the reduction is a many-one reduction of the counting functions, so hardness under Turing reductions follows. | `fpt_of_w1_of_minJump`, `fpt_of_w1_of_minJump_tree` |
| … even with a known optimum | **Proved.** Every minimum-jump extension of the lift has $\lvert V\rvert-1$ jumps. | `jumps_minJumpExts_lift` |
| … and a unique optimal bump set | **Proved.** In every minimum-jump extension of the lift each lower copy is followed by its own upper copy. | `nextOf_minJumpExts_lift` |
| Two-level split is parsimonious | **Proved.** `minJumpCount (LiftRel (Covers lt)) univ = extCount lt univ`; on codes `minJumpCountCode (liftCode P) = P.count`. | `minJumpCount_lift`, `minJumpCountCode_lift`, `minJumpCount_map` |
| Preserves bounded Hasse treedepth | **Proved**: at most twice. | `treedepthLE_lift`, `td_liftCode` |
| Preserves bounded Hasse treewidth | Not in Lean; follows from the treedepth bound and $\tw\le\td$ (one line, stated in the paper). The note's direct construction, width at most $2t+1$, is written only. | — |
| Preserves bounded pathwidth and forest modulators | **Written only.** | — |
| Bipartite ETH lower bound attributed to Philip–Vågset; separate six-cycle derivation | **Written only.** The attribution is in the note and was kept; no firstness is claimed. | Replay `jump_has_tw_eth_c6_replay.py`: 70 digraphs — passes. |
| Lean checks rational join gluing | **Verified.** | `JumpPreorderGlue.lean`, 4 theorem queries, standard axioms |
| Full exact height-two optimal-order bijection | **Verified.** `JumpPairLift.orderEquiv` is a bijection between dense position maps respecting `P` and dense maximum-bump orders of the lift. It speaks about position maps; new in the library: position maps and list extensions are inverse readings of the same extensions (`extPosEquiv`, `card_extPos`, `bumpPosEquiv`). | `JumpPairLift.lean`, `JumpPairLift.Dense` |
| Triple lift | **Verified, but it proves no bijection and no counting theorem**: bump bound, packed equivalences and the order reading only. The PR body's "triple lift" is not used by any headline claim. | `JumpCountingLift.lean` |
| Replays 2280 DP objectives, 5450 required-edge subsets, 76 pair-lift counts, C6 checks | **Run, all pass**, and the counts are as stated: 2,280; 5,450 on 408 posets (and 456 triple lifts); 76; 70. | 20 December 2026, 07:28–07:31 UTC |
| Signed rank projection counts feasible required-bump subsets | **Written only.** | Replay `jump-signed-selection-replay.py`: 1,172 histograms — passes; `jump_required_subsets_signed_replay.py`: 408 Hasse graphs and one join — passes. |
| Clique-width extension | **Written only.** Lean has the two-profile property and the port obstruction (`HasseTwoProfiles.lean`) and the extrema tests (`JumpCliqueExtrema.lean`). | Replay `directed_hasse_profile_replay.py`: 481 terms — passes; `jump-clique-extrema-replay.py`: 88 histograms — passes. |

One repair to the note: `JumpCountingLift.lean`, line 155 (`packedPos`), used `tac1 <;> tac2` where `;` suffices, which the `unnecessarySeqFocus` linter reports; under `-DwarningAsError=true` the file failed to build. The `<;>` was replaced by `;`; no proof changed. The note's own `check.sh` does not use that flag and passed before. The note's `check.sh` builds with `lake env lean` without `--trust=0`; the build below adds it.

The replays were read before running: none writes files, opens network connections or starts processes. They were run once, in the note's directory, with `timeout 1200 python3 <script>`; the slowest took 2 min 39 s (`jump-clique-extrema-replay.py`), the others under 15 s.

## What the kernel checked

```lean
HasseJump.fpt_of_w1_of_minJump (M : CostModel)
    (hmin : FPTComputable M heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    FPTComputable M posets (fun P : Poset => P.code.count)

HasseJump.fpt_of_w1_of_minJump_tree
    (hmin : FPTComputable treeModel heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    ∀ P, W1 treeModel P → FPT treeModel P
```

The [audit](lean/HasseJumpAudit.lean) restates the definitions by `rfl` and `Iff.rfl`: bumps of a list, jumps, dense position maps, the lift, packed orders, the bump set, the greatest number of bumps, the minimum-jump extensions and their count, covers, `minJumpCountCode`, the code of the lift, the problem `heightTwoTd`, and `FPTComputable` with its bound written out. It restates the parsimonious lift, the known optimum, the unique bump set, the height and treedepth bounds, the polynomial-time construction and the corollary with its conclusion `∀ P, W1 M P → FPT M P`.

* **Bumps and jumps** ([Basic.lean](lean/MathProofs/HasseJump/Basic.lean)). `bumps lt w` counts the consecutive pairs `a, b` of `w` with `lt a b`. `jumps lt w = w.length - 1 - bumps lt w`. The minimum-jump extensions of a set are its extensions with the most bumps; this is the set of extensions with the fewest jumps (`mem_minJumpExts_iff_jumps`).
* **Two readings of an extension.** The library counts extensions as lists. A list without repetitions gives its index map (`posUnder`); a dense position map places a list (`listUnder`). The two are inverse on extensions, so the dense position maps respecting `lt` are as many as the extensions (`card_extPos`). The bumps of a list without repetitions are counted by the elements whose successor is above them (`bumps_eq_card_filter`), which for an extension of the whole type is the size of its bump set, the object the note's files count (`bumps_eq_card`). Extensions with `k` bumps are in bijection with the dense position maps with `k` bumps (`bumpPosEquiv`).
* **The lift** ([PairLift.lean](lean/MathProofs/HasseJump/PairLift.lean)). `LiftRel P` relates `(a, false)` to `(b, true)` when `a = b` or `P a b`. It is a strict order of height at most two for every `P` (`liftIsStrictOrder`, `liftHeightTwo`, `heightLE_lift`) and its covers are its steps (`covers_lift`). The note's `orderEquiv` is re-proved with the rank of a vertex taken as its number of predecessors, so that no order instance is needed (`packedOfMaxOrder`).
* **Parsimony** ([Counting.lean](lean/MathProofs/HasseJump/Counting.lean)). `maxBumps_lift`: the lift of the covers of a strict order has at most `|V|` bumps and some extension attains them, so the minimum-jump extensions are exactly the orders with `|V|` bumps; `minJumpCount_lift` composes the three bijections. `jumps_minJumpExts_lift` and `nextOf_minJumpExts_lift` give the two extra properties of the headline.
* **Covers** ([Covers.lean](lean/MathProofs/HasseJump/Covers.lean)). In a finite strict order every comparison is a chain of covers (`transGen_covers`, by induction on the number of elements in between), so a list of the whole type without repetitions places every smaller element before every larger one as soon as it places every cover before the element it covers (`pairwise_covers_iff`), and the extensions of the order and of its cover relation coincide (`exts_covers`, `extCount_covers`). This is what lets the reduction lift the cover relation and keep the Hasse diagram small.
* **Treedepth** ([Treedepth.lean](lean/MathProofs/HasseJump/Treedepth.lean)). `liftForest` turns an elimination forest of depth `d` for a graph into one of depth `2d` for the lift of every relation inside the graph: an upper copy is the parent of its lower copy, the upper copy of the parent of a vertex is the parent of its upper copy, and the ancestor chains of the copies follow those of the forest (`anc_lift_true`). Every graph on a finite type has treedepth at most its number of vertices (`treedepthLE_card`, by the forest that links each index to its predecessor), so `td_liftCode` bounds the treedepth of the coded lift by twice the treedepth of the coded order.
* **Codes** ([Codes.lean](lean/MathProofs/HasseJump/Codes.lean)). `liftCode P` has `2N` elements, the copies of `v` being `2v` and `2v + 1` (`copy`, `copyE`), and its entries are decided by the parities of the indices and a cover bit read from the matrix (`liftCode_eq_ofRows`, `isCoverB_eq`). Minimum-jump counts commute with relabeling (`minJumpCount_map`), so the coded lift is parsimonious (`minJumpCountCode_lift`), a poset (`liftCode_isPoset`), of height at most two (`height_liftCode`) and of Hasse treedepth at most twice the original (`td_liftCode`). `pts_liftCode` and `pts_liftPoset` prove the construction polynomial in every cost model from the laws of the cost model, which gain no law: entries are read from the rows with defaults (`pts_entry`), a cover bit is a conjunction with the negation of a disjunction over a range (`pts_anyB`), the rows are two mapped ranges, and a code is assembled from a list of rows (`pts_ofRows`).
* **The corollary** ([Hardness.lean](lean/MathProofs/HasseJump/Hardness.lean)). `heightTwoTd` is the parameterized problem of the posets of height at most two, with the Hasse treedepth as parameter and the number of elements as size. `fpt_of_w1_of_minJump` composes: the lift in polynomial time (`pts_liftPoset`), its parameter at most `2 (td + h)` (`heightTwoTd_param`), its size at most twice the original (`heightTwoTd_size`), the count of the order equal to the count of the lift, and the time bound carried along a map with polynomial time, bounded parameter and bounded size, with the monotone majorant `sup f` of the bound in place of the bound. The resulting bound is `(C' + sup f (2k) · 3^c) · (|P| + 1)^(c' + c)` with `k = td + h`. Composing with `HasseTreedepth.Param.fpt_of_w1`, whose only input is the counting algorithm, gives `∀ P, W1 M P → FPT M P`.

## Remaining gaps

**G1 (open, reduced). The algorithm.** Proved in tranches 2 and 3: the path-block lemma in its labeling form (the objective), gluing along a bag (the join step), the states and the recurrence as definitions, the bridge between the programme's positions and the elements, the preservation of the invariant `Correct` by `init`, `forgetTab`, `join` and `arcStep`, and `run = maxBumps` on a schedule of an elimination forest of the cover graph, without weights. Still open: the bound `b^b 4^b` on the number of states, the running time $2^{O(t\log t)}\operatorname{poly}(n)$ in a cost model (no cost-model law for the programme yet), the contraction form of the path-block lemma, the nonnegative-weight variant, and the passage from a tree decomposition of the Hasse diagram to a schedule of an elimination forest. The programme runs on an elimination-forest schedule, not on a nice tree decomposition; the library has no tree decomposition.

**G2 (open). The structure of the lift beyond treedepth.** Width at most `2t+1` for the lifted decomposition, pathwidth, and the modulator of size `2K` to forests of diameter at most five are written only. The treedepth bound is proved, which gives the treewidth bound up to the one-line `tw ≤ td`, not in Lean.

**G3 (open). Treewidth as the parameter in Lean.** The Lean corollary uses the treedepth. A treewidth statement needs treewidth in Lean and `tw ≤ td`.

**G4 (open). The signed counting, the clique-width extensions and both ETH lower bounds** are written only; see the statement check. The source of the hardness in the note is the interval-star reduction of draft #194 with a star modulator; in Lean it is the Hasse-treedepth family of #191. The forest-modulator route is not formalized.

**G5 (closed). Counting minimum-jump extensions is hard at height two, with the known optimum and the unique optimal bump set.** `fpt_of_w1_of_minJump`, `jumps_minJumpExts_lift`, `nextOf_minJumpExts_lift`.

Outside the headline and not checked: the running time of the seven replays as evidence for the written algorithms (they are enumerated checks on small inputs), and the novelty of the two-level lift, for which no firstness is claimed. Prior art found on 20 December 2026 by two web searches: Dittmer and Pak, counting linear extensions of posets of height two is #P-complete (arXiv:1802.06312); Eiben, Ganian, Kangas and Ordyniak, counting linear extensions is fixed-parameter intractable in the treewidth of the cover graph (ESA 2016); the arboreal jump number (arXiv:2209.01270) is a different problem. Both are cited in the paper.

## Provenance and integration

Incoming draft [#196](https://github.com/derekblair/math-proofs/pull/196) at `828b529b1b` adds one directory, [research/reports/2026-11-29-hasse-jump-treewidth](research/reports/2026-11-29-hasse-jump-treewidth/), with the note (`README.md` and four Markdown files), five Lean files, `check.sh` and seven Python replays. Merge `59ad56754c` first brought in master `0129199622` without conflicts. The note's Markdown, `check.sh` and replays are unchanged; its `README.md` gains Section 8 (verified status) and two corrected sentences; `JumpCountingLift.lean` has the linter repair; `Jump196Audit.lean` is added to the directory as the audit of the five files.

Tranche 1 added seven modules under [lean/MathProofs/HasseJump/](lean/MathProofs/HasseJump/), the umbrella [HasseJump.lean](lean/MathProofs/HasseJump.lean), one import in `lean/Mathproofs.lean`, the audit [HasseJumpAudit.lean](lean/HasseJumpAudit.lean), the proof map [hasse-jump.md](lean/docs/hasse-jump.md), the paper with its README under [preprints/hasse-jump-treewidth/](preprints/hasse-jump-treewidth/), one entry in `CONTENTS.md`, and this record.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `Basic` | 427 | 88 | 70 | bumps, jumps, successors, dense position maps; lists and position maps as inverse readings of extensions; bumps as a bump set |
| `PairLift` | 391 | 68 | 59 | the two-level lift: strict order of height two, covers are steps, bump bound, packed orders, the bijection |
| `Covers` | 129 | 17 | 15 | comparisons are chains of covers; extensions of the order and of its covers coincide |
| `Counting` | 267 | 45 | 39 | minimum-jump extensions, the parsimonious lift, known optimum, unique optimal bump set |
| `Treedepth` | 181 | 29 | 24 | the lift of an elimination forest, height of the lift |
| `Codes` | 522 | 76 | 61 | relabeling, `treedepthLE_card`, the coded lift and its properties, the polynomial-time construction |
| `Hardness` | 113 | 17 | 13 | the problem `heightTwoTd`, the lift in polynomial time, the corollary and its tree-machine form |
| `HasseJump` (umbrella) | 7 | 0 | 0 | imports |

Every declaration of the seven modules is inside `namespace HasseJump`, including the `Fintype` instances of `Basic.lean` (`extPosFintype`, `bumpPosFintype`) and the `DecidableRel` instances of `Covers.lean` and `Codes.lean`, so the tranche adds no root-level name and no name to a namespace of Mathlib. The development compiles, one process at a time, ran before the final build without the lock: the 44 `HasseTreedepth` modules into scratch (19 December 2026, 19:02–19:06 UTC), then the seven new modules and the audit as they were written, then the note's six modules.

## Fresh build, audit and replay

Verified on nibbles, 20 December 2026 UTC, from 09:27:34 to 10:13:35, on the sources at head `9d75bddad631b727f682a507822b503417028662`; the commits made after the run change no Lean input. **Lock.** The global `/tmp/math-lean-build.lock` was held by another lane when the run was ready at 08:27:05 UTC. The run waited for it, without a private fallback, and acquired it at 09:27:34 UTC, after 60 minutes 29 seconds. The fresh builds, the audits and the two replays held it from 09:27:34 to 10:13:35 UTC and released it; it was free at the next probe. Before each step this run waited for at least 8 GiB of available memory, since other lanes hold swap full and available memory is the guard. The smallest sample of available memory at a check was 21,916,296 kB; the gate never waited. The free space on the root filesystem was 160,106,082,304 bytes when the lock was acquired and 160,199,761,920 bytes at the end, above the 100 GiB floor. Build outputs went to session scratch under `~/projects/math/working/scratch-196/`. The note's `check.sh` was not run as a script; its steps were, with `--trust=0` and `-DwarningAsError=true`, from fresh copies. Local verification was independent of GitHub Actions.

Earlier uses of the lock by this lane, for the record: on 19 December 2026 a first invocation acquired the lock at 18:58:33 UTC and released it at 19:00:15 UTC without compiling anything (a units error in the memory gate of the first version of the build script); a second acquired it at 19:17:41 UTC and built the note's five files until 19:31:59 UTC, which is when `JumpCountingLift.lean` failed under `-DwarningAsError=true` (the linter repair above). The paper was built twice with Tectonic 0.17.0 outside the lock; it is not a Lean build.

1. Used elan Lean 4.35.0 (`leanprover--lean4---v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on nibbles. All nine of its dependency checkouts matched `lean/lake-manifest.json` and were clean. They hold 9,049 dependency `.olean` files; the SHA-256 of the sorted list of their per-file SHA-256, taken relative to the packages directory, was `5ee8ada5ce03c010a5a3df1e98cd3ad61f0bed5d1634413713ea0fcf7878acb4`.
2. Copied the 51 library modules and the audit, and the note's five files and their audit, into fresh directories. Compiled the library from an empty output tree in import order, in 52 invocations, with only that tree added to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R SRC -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. The 52 module logs were empty except the audit's two lines; the 52 modules took 124.0 seconds in total. The slowest module, `BuildGadget`, took 8.80 s; the largest peak memory was that of `BuildGadget`, 3,340,172 kB. The new modules took 1.33 s (`Basic`), 1.28 s (`PairLift`), 0.85 s (`Covers`), 1.01 s (`Counting`), 0.86 s (`Treedepth`), 1.48 s (`Codes`) and 1.32 s (`Hardness`), with peaks of 1,883,832 kB, 1,885,984 kB, 1,869,496 kB, 1,882,068 kB, 1,880,248 kB, 2,006,680 kB and 3,227,748 kB; the audit took 1.52 s with a peak of 3,227,528 kB. Every copied input was compared byte for byte with the worktree after the run.
3. Compiled the note's five files and their audit from an empty output tree, in 6 invocations, with the same flags, each file as a module under the note's directory as root. They took 704.7 seconds in total, since each imports all of Mathlib: `JumpPreorderGlue` 117.8 s, `JumpPairLift` 135.0 s, `JumpCountingLift` 110.5 s, `HasseTwoProfiles` 106.5 s, `JumpCliqueExtrema` 112.6 s, `Jump196Audit` 122.2 s; the largest peak was that of `HasseTwoProfiles`, 3,984,704 kB. The five files' logs contain their 29 `#print axioms` lines only; all name subsets of `[propext, Classical.choice, Quot.sound]`.
4. Ran `lean --trust=0 -s 65536 -DwarningAsError=true` on the library audit (as the module `HasseJumpAudit`). It passed at 09:29:39 UTC. The library modules make no explicit `#print axioms` queries; the audit makes one `collectAxioms` sweep over every declaration of the 51 modules, private ones included, rejecting any axiom outside `[propext, Classical.choice, Quot.sound]` and counting modules, declarations and theorems per module. Its computability check printed `bumps [1,2,3] = 2, [2,1,3] = 1, [3,2,1] = 0; lift rows of 0 < 1: 4 rows of 4; cover bits of 0 < 1 < 2: true true false`.
5. Ran `leanchecker --fresh -v HasseJumpAudit`. It imports the umbrella and the Hasse-treedepth family and replays every constant of its import closure, Mathlib included, into an empty kernel environment. The replay passed at 09:45:32 UTC with exit 0, after 248.7 seconds. A replay of the nonexistent module `MathProofs.HasseJump.Missing` was refused with exit 1.
6. Ran `leanchecker --fresh -v Jump196Audit`. It imports the note's five files and replays their import closure, which is all of Mathlib. The replay passed at 10:13:33 UTC with exit 0, after 1,681 seconds (28 minutes). A development replay of the same audit, on the same sources, had passed outside the lock between 08:25:36 and 09:02:49 UTC (37 minutes, beside other lanes' builds).

| Note modules (import closure: all of Mathlib) | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| `JumpPreorderGlue`, `JumpPairLift`, `JumpCountingLift`, `HasseTwoProfiles`, `JumpCliqueExtrema` | 5 | 135 | 112 |

```text
modules=5 declarations=135 theorems=112 axioms=#[propext, Classical.choice, Quot.sound]
```

| Project modules in the import graph of `HasseJumpAudit` | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| The seven `HasseJump` modules | 7 | 340 | 281 |
| The 43 `HasseTreedepth` modules they import (unchanged from #191) | 43 | 5,033 | 3,562 |
| With the `HasseJump` umbrella | 51 | 5,373 | 3,843 |

```text
modules=51 declarations=5373 theorems=3843 axioms=#[propext, Classical.choice, Quot.sound]
```

The seven modules, the umbrella and the audit (2,245 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration; the word `axiom` occurs in the audit's sweep and in docstrings. The note's five files (896 lines) likewise; the word `admit` occurs in a docstring of `JumpCliqueExtrema.lean` ("the three remaining rectangles admit independent empty-safe extremum tests"). The verification changes pass `git diff --check`.

## Tranche 2: the algorithm side

Four modules under [lean/MathProofs/HasseJump/](lean/MathProofs/HasseJump/), all in `namespace HasseJump`, imported by the umbrella [MathProofs/HasseJump.lean](lean/MathProofs/HasseJump.lean) (`Selection` and `Glue` before `PairLift`; `Program` and `Correct` after it). They add no law to the cost model and no name to a namespace of Mathlib.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `Selection` | 899 | 117 | 106 | selections, labelings, feasibility; `selOf_feasible`, `feasible_realized`, `exists_feasible_of_maxBumps`, `cardRel_le_maxBumps` |
| `Glue` | 297 | 54 | 47 | `lvl`, `base`, `off`; `exists_glue` |
| `Program` | 383 | 99 | 48 | `State`, `Table`, `Schedule`, `vecs`, `allCodes`, `allStates`, `forgetTab`, `join`, `arcStep`, `arcsFold`, `nodeTab`, `isChild`, `store`, `run` |
| `Correct` | 372 | 70 | 58 | `codeL`, `inBits`, `outBits`, `stateOf`; `cnt_codeL`, `cnt_codeL_append`, `codeL_mono`, `stateOf_mem_allStates`; `Real`, `Correct` |
| Total | 1,951 | 340 | 259 | |

The code of a *state* on a bag of `b` positions is a self-consistent list `g` (`g p` counts the positions weakly below `p`) with one selected incoming and one selected outgoing bit per position; `allStates b` is their universe (`(b+1) ^ b` candidate codes, `4 ^ b` bit pairs). A *schedule* lists every vertex with its ancestor chain from the root, children before parents; `nodeTab` joins the forgotten tables of the children and introduces the arcs between the vertex and its ancestors; `run` folds over the schedule and sums the maxima at the roots.

**What is proved.**
* *The objective* ([Selection.lean](lean/MathProofs/HasseJump/Selection.lean)). A selection `S` is feasible for `cov` when `S ⊆ cov`, at most one selected arc enters and one leaves every element, and some `lam` is equal on the selected arcs and strictly increasing on the others (`Feasible`, `LabelOk`). For the covers of a strict order, the bump arcs of a dense position map respecting the order are feasible (`selOf_feasible`): the labeling subtracts from every position the number of bump arcs ending at or before it, and along an unselected cover the positions grow by more than that number, since otherwise the cover would contain an intermediate element or would itself be a bump. A feasible selection is below the bumps of a linear extension (`feasible_realized`): the extension lists the levels of a labeling in increasing order, each level by `chainList`, which puts a minimal element first, alone or with its successor, each selected arc consecutive. So the greatest size of a feasible selection is the greatest number of bumps (`exists_feasible_of_maxBumps`, `cardRel_le_maxBumps`).
* *Gluing* ([Glue.lean](lean/MathProofs/HasseJump/Glue.lean)). Two labelings with the same levels on a bag `B`, on regions meeting only in `B`, glue to a labeling that orders each region as its own labeling does, ties included (`exists_glue`): every value `v` moves to `M · lvl v + off v`, the second side shifted by `N + 1` when its offset is positive.
* *The bridge* ([Correct.lean](lean/MathProofs/HasseJump/Correct.lean)). On a bag without repetitions the code of a labeling counts itself (`cnt_codeL`) and is one of the programme's codes, so the state of a selection with a labeling is one of the programme's states (`stateOf_mem_allStates`); the code orders the bag elements as the labeling does (`codeL_mono`); a code recomputed below a position is the code of the shorter bag (`cnt_codeL_append`, the `forgetTab` step); the selected bits are the selected arcs (`inBits_getD`, `outBits_getD`). `Real` and `Correct` state the invariant of the tables.

**What is not proved.** The four preservation lemmas (`init` for no arcs, `forgetTab`, `join` with `exists_glue`, `arcStep`), the composition over a schedule (`run = maxBumps` for a schedule that is an elimination forest of the cover graph), the bound `b^b 4^b` on the number of states and the running time in a cost model. During development the programme was run on elimination-forest schedules of the three-chain (2 bumps), the antichain (0), the V (1), the three-star (1), the diamond (2) and the four-chain (3), all as expected; these are enumerated checks, now in the audit, not a correctness proof. (Tranche 3 proves that each of the six schedules is a schedule to which `run_eq_maxBumps` applies.)

### Fresh build, audit and replay (tranche 2)

Verified on nibbles, 20 December 2026 UTC, from 18:23:07 to 18:34:18, on the sources at head `74c483557f374234d6104cb4c753c249c32d6224` (the record written after the run changes no Lean input). **Lock.** The global `/tmp/math-lean-build.lock` was free; the run acquired it at 18:23:07 UTC and released it at 18:34:18 UTC. A first invocation at 18:22:28 UTC copied the Hasse-treedepth modules into the wrong directory, failed on the first import and released the lock after compiling nothing. Before each step the run waited for at least 8 GiB of available memory; the smallest sample at a check was 21,400,664 kB; the gate never waited. The free space on the root filesystem was 158,319,161,344 bytes at the start and 158,119,419,904 bytes at the end, above the 100 GiB floor. Build outputs went to session scratch (`~/projects/math/working/scratch-196/f2/`). Local verification was independent of GitHub Actions.

1. Same toolchain (Lean 4.35.0) and Mathlib as tranche 1; the dependency checkouts are the same read-only ones: all nine at the revisions of `lean/lake-manifest.json` and clean. They hold 9,049 dependency `.olean` files; the SHA-256 of the sorted list of their per-file SHA-256, with paths as `packages/<name>/.lake/build/lib/lean/...` resolved relative to the packages directory, is `f9b770e2c57287256e4e11712eb850c7dbf0621ae2ceadaec586ec56badc84f0` in this run's convention (the tranche-1 record gives `5ee8ada5…` for the same files under its own listing; the two conventions were not reconciled, and the revisions above are the check that matters).
2. Copied the 55 library modules and the audit into a fresh directory. Compiled from an empty output tree in import order, in 56 invocations, with the flags of tranche 1. All 56 logs were empty except the audit's 15 output lines. The 55 modules took 161.5 seconds and the audit 16.1 seconds. The slowest modules were `WeftReduction` (10.74 s), `BuildGadget` (10.34 s) and `BuildWeftClique` (9.89 s); the largest peak memory was that of `BuildGadget`, 3,362,432 kB. The new modules took 2.57 s (`Selection`), 1.29 s (`Glue`), 1.20 s (`Program`), 1.23 s (`Correct`) and 1.19 s (umbrella), with peaks of 1,950,952 kB, 1,890,960 kB, 1,896,136 kB, 1,894,748 kB and 3,212,532 kB; the audit took 16.1 s with a peak of 3,252,036 kB. The copied inputs were compared byte for byte with the worktree after the run (56 files identical).
3. Ran the audit with `--trust=0 -DwarningAsError=true`: it passed at 18:26:20 UTC; its `collectAxioms` sweep found no axiom outside `[propext, Classical.choice, Quot.sound]` in any declaration of the 55 modules, private ones included, and its computable checks passed.

| Project modules in the import graph of `HasseJumpAudit` | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| The four tranche-2 modules | 4 | 340 | 259 |
| The seven tranche-1 `HasseJump` modules and the umbrella | 8 | 340 | 281 |
| The 43 `HasseTreedepth` modules (unchanged from #191) | 43 | 5,033 | 3,562 |
| Total | 55 | 5,713 | 4,102 |

```text
modules=55 declarations=5713 theorems=4102 axioms=#[propext, Classical.choice, Quot.sound]
programme: three-chain 2, antichain 0, V 1, star 1, diamond 2, four-chain 3; states 1: 4, 2: 48; codes 2: 3
```

4. Ran `leanchecker --fresh -v HasseJumpAudit`: it replayed the import closure into an empty kernel environment and passed at 18:34:18 UTC with exit 0, after 478.0 seconds (beside other lanes' builds).

The four new modules, the umbrella and the audit (1,960 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration; the word `axiom` occurs in the audit's sweep and in docstrings. The note's five Lean files are unchanged since tranche 1 and keep that tranche's verification (their audit `Jump196Audit.lean` is also unchanged, SHA-256 `2fde5d6a…`); they were not rebuilt in tranche 2.

### The paper (tranche 2; superseded by the 8-page tranche-3 paper)

[paper.pdf](preprints/hasse-jump-treewidth/paper.pdf): 7 pages, letter, with a new Section 8 on the objective, gluing, the states and the recurrence, and the written-only list updated. Built twice from [paper.tex](preprints/hasse-jump-treewidth/paper.tex) as in tranche 1 (Tectonic 0.17.0, `--only-cached --untrusted --keep-logs`, `SOURCE_DATE_EPOCH=1797907200`, an empty `fontconfig` file) in fresh scratch directories; the two PDFs are identical and equal to the committed one. One TeX warning, an underfull box in a paragraph of the unchanged note section (present in the tranche-1 build as well).

| File | SHA-256 |
|---|---|
| `paper.tex` | `2c3458278c7fb07169d3d2788200d4c7d265faca87df35077cf971bb2e281227` |
| `paper.pdf` | `88fdeedff3acf0c9fed5a686041c632769cc6e479462c85b2cd0195d60d64939` |
| `lean/HasseJumpAudit.lean` | `f30aa4b7b100c7b54f9eaa43a69f5880b68d49b35afd0ecee7a2b4acda7b150e` |

## Tranche 3: the correctness of the programme

Two modules under [lean/MathProofs/HasseJump/](lean/MathProofs/HasseJump/), both in `namespace HasseJump`, imported by the umbrella [MathProofs/HasseJump.lean](lean/MathProofs/HasseJump.lean) (`Steps` after `Correct`; `Run` after `Steps`). They import nothing new from the Hasse-treedepth family beyond what tranche 1 already imports (`Run` uses `Anc`, the ancestor relation of an elimination forest, through `Treedepth`). No definition of the programme changes: the four tranche-2 modules are unchanged except for the docstring of `Correct`, which no longer says that the preservation of the invariant is unproved. They add no law to the cost model and no name to a namespace of Mathlib.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `Steps` | 1,248 | 114 | 98 | `noArcs`, `unionR`, `addArc`, `endsOf`, `Apart`; `real_of_sub`, `real_addArc`, `real_removeArc`; `exists_glue_real`, `merge_stateOf`; `init_correct`, `forgetTab_correct`, `arcStep_correct`, `join_correct` |
| `Run` | 1,939 | 190 | 150 | `Chain`, `IsSched`; `vtx`, `anc`, `bagp`, `tree`, `kids`, `arcsAt`, `arcsTree`, `arcsTo`; `joinFold_correct`, `arcsFold_correct`; `store_correct`; `roots`, `maxSel`; `cardRel_split`, `cardRel_le_run`, `run_le_maxSel`, `run_eq_maxSel`, `coversB_asym`, `coversB_labelable`, `maxSel_coversB`, `run_eq_maxBumps` |
| Total | 3,187 | 304 | 248 | |

**What is proved.**
* *The steps* ([Steps.lean](lean/MathProofs/HasseJump/Steps.lean)). Two relations of arcs are *apart* with respect to a bag `B` (`Apart`) when no arc is in both and every element that carries arcs of both is in `B`; their selections glue along the bag. The empty table is correct for the relation with no arcs (`init_correct`). If `T` is correct for `E` on `B ++ [c]`, then `forgetTab T` is correct for `E` on `B` (`forgetTab_correct`): restricting the state of a selection to the first positions of the bag gives its state on the shorter bag (`forget_stateOf`). If `T` is correct for `E` on `B`, where `B[pa] = u`, `B[pb] = v` and `E u v = false`, then `arcStep U pa pb T` is correct for the relation with the arc added (`arcStep_correct`). An entry of the step for a state `s` is either the value of an entry of `T` of state `s`, whose code is strict on the arc, so that the labeling of the entry is strict on the new arc and its selection stays realized with the arc unselected (`real_of_sub`); or one more than the value of an entry of `T` whose state is that of `s` with the two slots of the arc cleared and whose code ties the two positions, so that the labeling ties `u` and `v`, the slots are free, and the selection with the arc added is realized (`real_addArc`). A selection that does not use the new arc is covered as before; one that uses it is covered through the selection without it (`exists_removeArc`, `real_removeArc`). If `T₁` is correct for `E₁` and `T₂` for `E₂` on `B`, and `E₁` and `E₂` are apart, then `join U T₁ T₂` is correct for their union (`join_correct`): two realized selections whose states are compatible (equal codes, no slot used twice) are jointly realized for the union of the relations by the glued labeling of tranche 2, with the code of the first (`exists_glue_real`), and the state of the union is the merge of the two states (`merge_stateOf`).
* *Schedules* ([Run.lean](lean/MathProofs/HasseJump/Run.lean)). `Chain parent x a` says that `a` is the chain of ancestors of `x` from the root; a vertex has one chain (`chain_unique`). `IsSched parent S` says of a schedule that no vertex is scheduled twice, every entry carries the chain of its vertex, every vertex is scheduled, and a vertex comes before each of its ancestors. The bag of a position is its chain then its vertex (`bagp`); its *tree* is the set of positions whose bag extends its bag (`tree`); its *children* are the earlier positions whose chain is its bag (`kids`); the arcs introduced at a position join its vertex to its ancestors (`arcsAt`), and the arcs of its tree are those introduced in it (`arcsTree`). On a schedule the trees of two children are disjoint (`tree_kids_disjoint`) and their arcs are apart with respect to the parent's bag (`apart_arcsTree_kids`); the arcs of a tree are the arcs introduced at the position or in the tree of a child (`arcsTree_eq`).
* *The folds.* A fold of joins over the forgotten tables of the children, each correct for its relation on the parent's bag extended by its own vertex, the relations pairwise apart, is correct for the union of the relations (`joinFold_correct`). A fold of arc steps that introduces the arcs between a vertex and its ancestors (`arcsTo`) is correct for the arcs it introduces (`arcsFold_correct`), when the vertex carries none of the earlier arcs towards its ancestors.
* *The invariant along the schedule.* The table at a position is the node table of its vertex with the tables of its children (`store_nth`). By induction on the position, the table at every position of a schedule is correct for the arcs of its tree on its bag (`store_correct`).
* *The value.* `maxSel cov` is the greatest size of a selection realized for `cov`. Every realized selection is at most the programme (`cardRel_le_run`): its pieces along the trees of the roots are realized for the arcs of their trees, since every arc of the relation is introduced in the tree of a root (`arcsTree_cov`, `cardRel_split_roots`), and the table of each root covers its piece. The programme is at most `maxSel cov` (`run_le_maxSel`): the selections attaining the maxima of the roots' tables are united and every vertex is labeled by the labeling of its own tree, which is well defined since the trees of distinct roots are disjoint (`tree_roots_disjoint`); the union is realized because every arc of the relation lies in a single tree. Both directions need that the relation is asymmetric and that the two ends of every arc are ancestor and descendant; the second also needs a labeling of the vertices that is strictly increasing on every arc. So `run U cov v0 S = maxSel cov` for every universe `U` of states (`run_eq_maxSel`).
* *The covers of a strict order.* The covers are asymmetric (`coversB_asym`), and the positions in a linear extension label them strictly (`coversB_labelable`). The greatest size of a selection realized for the covers is the greatest number of bumps (`maxSel_coversB`): a realized selection is feasible and so below the greatest number of bumps (`cardRel_le_maxBumps`), and a feasible selection of that size is realized (`exists_feasible_of_maxBumps`). Hence `run_eq_maxBumps`.

**The statement.**

```lean
theorem HasseJump.run_eq_maxBumps {V : Type*} [DecidableEq V] [Fintype V] {lt : V → V → Prop}
    [DecidableRel lt] [IsStrictOrder V lt] {parent : V → Option V} {S : Schedule V}
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S) (v0 : V) :
    run allStates (coversB lt) v0 S = maxBumps (R := lt) univ
```

`hcomp` says that the two ends of every cover of `lt` are ancestor and descendant in the forest `parent`: the forest is an elimination forest of the cover graph.

The audit restates `store_correct`, `run_eq_maxSel` and `run_eq_maxBumps`, and proves the hypotheses of the last on six small schedules, on `Fin 3` and `Fin 4`: the three-chain, the antichain, the V, the three-star, the diamond and the four-chain. For each, the schedule of the tranche-2 check is proved to be an `IsSched` of a forest in which the ends of every cover are ancestor and descendant (the covers are enumerated by `decide`, as are the order laws), and the covers of the order, decided from the order, are proved equal to the relation of arcs of the check. So the values that the programme computes on those schedules in the audit — 2, 0, 1, 1, 2 and 3 — are the greatest numbers of bumps of those six orders: the hypotheses are satisfiable, and the computable checks of tranche 2 are instances of the theorem.

**What is not proved.** The bound `b^b 4^b` on the number of states on a bag of `b` positions, the running time $2^{O(t\log t)}\operatorname{poly}(n)$ in a cost model (the library has no law for the programme), the variant with nonnegative binary bump weights, the contraction form of the path-block lemma, and the passage from a tree decomposition of the Hasse diagram to a schedule of an elimination forest (the library has no tree decomposition). The theorem is about the value of the programme on a schedule; it is not a statement about the time or the space of a computation, so it adds nothing to the corollary of tranche 1, which stands on the counting side.

### Fresh build, audit and replay (tranche 3)

Verified on nibbles, 21 December 2026 UTC (the evening of 20 December, local time), from 01:07:59 to 01:15:20, on the sources at head `36ebe13ee581ed454b601afee0c3f0306fdde42d` (the record written after the run changes no Lean input). **Lock.** A first invocation started at 00:52:12 UTC, copied the inputs, found the global `/tmp/math-lean-build.lock` held by another lane and waited for it; it was withdrawn at about 00:57 UTC, before acquiring the lock and without compiling anything, because the audit gained the six instances above in the meantime. The second invocation requested the lock at 01:07:58 UTC, acquired it at 01:07:59 UTC and released it at 01:15:20 UTC; another lane held it at the next probe. Before each step the run waited for at least 8 GiB of available memory; the smallest sample at a check was 21,927,520 kB; the gate never waited. The free space on the root filesystem was 150,034,563,072 bytes at the start and 149,885,513,728 bytes at the end, above the 100 GiB floor. Build outputs went to session scratch (`~/projects/math/working/scratch-196/f3/`). Local verification was independent of GitHub Actions.

1. Same toolchain (Lean 4.35.0) and Mathlib as tranches 1 and 2; the dependency checkouts are the same read-only ones: all nine at the revisions of `lean/lake-manifest.json` and clean. They hold 9,049 dependency `.olean` files; the SHA-256 of the sorted list of their per-file SHA-256, with paths `<package>/.lake/build/lib/lean/...` relative to the packages directory, is `f9b770e2c57287256e4e11712eb850c7dbf0621ae2ceadaec586ec56badc84f0`, the value of the tranche-2 record (taken with the paths relative to `.lake` instead, it is `03930ea326e6d0fb1e2351e980fd444c5b0bb5ff818767e02c871db272f8f6ed`; this settles the convention the tranche-2 record left open).
2. Copied the 57 library modules of the import closure, the `HasseTreedepth` umbrella (not in the closure and not compiled) and the audit into a fresh directory (59 files). Compiled the 57 modules from an empty output tree in import order, in 57 invocations, with the flags of tranche 1. All 57 logs were empty. The 57 modules took 137.5 seconds in total. The slowest modules were `BuildGadget` (10.59 s), `BuildWeftClique` (8.80 s), `WeftReduction` (8.38 s), `BuildFellows` (8.34 s) and `WeftReductionWide` (7.78 s); the largest peak memory was that of `BuildGadget`, 3,369,512 kB. The new modules took 1.62 s (`Steps`) and 2.47 s (`Run`), with peaks of 1,969,932 kB and 2,040,544 kB. The copied inputs were compared byte for byte with the worktree after the run and again with the worktree at `36ebe13ee5` when this record was written (59 files identical, both times).
3. Ran the audit with `--trust=0 -DwarningAsError=true`: it passed at 01:11:00 UTC after 21.9 seconds, with a peak of 3,287,284 kB. Its `collectAxioms` sweep found no axiom outside `[propext, Classical.choice, Quot.sound]` in any declaration of the 57 modules, private ones included. Its six instances of the main theorem type-checked, and its computable checks passed, among them the programme on the six schedules.

| Project modules in the import graph of `HasseJumpAudit` | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| The two tranche-3 modules | 2 | 304 | 248 |
| The four tranche-2 modules | 4 | 340 | 259 |
| The seven tranche-1 `HasseJump` modules and the umbrella | 8 | 340 | 281 |
| The 43 `HasseTreedepth` modules (unchanged from #191) | 43 | 5,033 | 3,562 |
| Total | 57 | 6,017 | 4,350 |

```text
modules=57 declarations=6017 theorems=4350 axioms=#[propext, Classical.choice, Quot.sound]
theorem on six schedules (values = greatest numbers of bumps): three-chain 2, antichain 0, V 1, star 1, diamond 2, four-chain 3
programme: three-chain 2, antichain 0, V 1, star 1, diamond 2, four-chain 3; states 1: 4, 2: 48; codes 2: 3
```

4. Ran `leanchecker --fresh -v HasseJumpAudit`: it replayed the import closure into an empty kernel environment and passed at 01:15:20 UTC with exit 0, after 260.2 seconds, beside other lanes' builds.

The two new modules and the audit (3,811 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration; the word `axiom` occurs in the audit's sweep and in docstrings. The note's five Lean files are unchanged since tranche 1 and keep that tranche's verification; they were not rebuilt in tranche 3.

### The paper (tranche 3)

[paper.pdf](preprints/hasse-jump-treewidth/paper.pdf): 8 pages, letter, with a new Section 8 on the steps, the schedules and `run = maxBumps` (Theorems 8.1 and 8.3, Definition 8.2), its last paragraph on the audit's six instances, and the written-only list reduced to what remains (Section 9, first item). Built twice from [paper.tex](preprints/hasse-jump-treewidth/paper.tex) as in tranches 1 and 2 (Tectonic 0.17.0, `--only-cached --untrusted --keep-logs`, `SOURCE_DATE_EPOCH=1797907200`, an empty `fontconfig` file) in fresh scratch directories, outside the lock; the two PDFs are identical and equal to the committed one. One TeX warning, the underfull box in a paragraph of the unchanged note section, present in the earlier builds as well. The paper claims only what is proved: the abstract, the introduction and Section 9 say that the bound on the number of states, the running time, the weighted variant, the contraction form and the passage from a tree decomposition are not in Lean.

| File | SHA-256 |
|---|---|
| `paper.tex` | `2bce6d884efdf2784c048d4d3ef6e7536cc2bbf25819c5b97cd0699c6749315e` |
| `paper.pdf` | `096153e4750bdc77bf49ae01dac69dacd54a62192cd61846cded796e0c72fb29` |
| `lean/HasseJumpAudit.lean` | `80766c61fda202bdf127130673a80f5bba17cc3d6d4d53e838b0d5e82011f354` |
| `lean/MathProofs/HasseJump/Steps.lean` | `e585cba4edb514cbadbdaafe9bcbf49f0eeb41c8b08030d35cee1b1b4fb53a9a` |
| `lean/MathProofs/HasseJump/Run.lean` | `425c1dd833bba3dbe12439bf2d5eb3408c9aba6a96f7266c3a2868e05b727dde` |

## Replays

Run once, 20 December 2026 UTC, 07:28–07:31, from the note's directory with Python 3.12.3, each under `timeout 1200`, all with exit 0:

| Script | Result line | Seconds |
|---|---|---:|
| `jump-dp-replay.py` | 2280 weighted/unweighted DP-to-literal checks; 70 height-two gadget checks; 76 literal pair-lift count checks | 1 |
| `jump-hasse-witness-replay.py` | verified 5450 required adjacency subsets on 408 posets; 456 triple lifts; malformed cycles/loops rejected | 14 |
| `jump_has_tw_eth_c6_replay.py` | 70 directed graphs checked by exhaustive matching and subset search | < 1 |
| `jump-signed-selection-replay.py` | 1172 exact feasible-subset and weighted-optimum histograms vs all literal orders | 1 |
| `jump_required_subsets_signed_replay.py` | 408 Hasse graphs through order 5 passed signed ranks vs direct linear orders; a genuine two-child join passed | < 1 |
| `directed_hasse_profile_replay.py` | 481 directed terms verified, 480 randomized Hasse DAGs, 359 two-profile fibers | < 1 |
| `jump-clique-extrema-replay.py` | 88 explicit clique-extrema DP histograms match literal linear extensions/subsets | 159 |

## The paper (tranche 1)

[paper.pdf](preprints/hasse-jump-treewidth/paper.pdf): 6 pages, letter (tranche 1; superseded by the tranche-2 and tranche-3 papers above). Built twice from [paper.tex](preprints/hasse-jump-treewidth/paper.tex) with Tectonic 0.17.0 (`--only-cached --untrusted --keep-logs`, `SOURCE_DATE_EPOCH=1797907200`, an empty `fontconfig` file) in fresh scratch directories; the two PDFs are identical and equal to the committed one. No LaTeX warnings.

| File | SHA-256 |
|---|---|
| `paper.tex` | `747cbd9a4a317eb784238030e876acb8d1757e7546de39f50b23ccd6fd4d5963` |
| `paper.pdf` | `a455259689f110c9bdeee9e7680f92aaff1f1e076ee36cf4e0a8324cfc01c18e` |
| `lean/HasseJumpAudit.lean` | `58b2031cf792c556b85041d354617a68b14cdf9529232be83444276c1a63657c` |
| `Jump196Audit.lean` (note directory) | `2fde5d6af0c3f9df0b06b1a5c8656829d4b3c52055199f5e17c4f16190dda430` |

The tranche-1 paper claimed only what was proved: its Section 7 listed the seven written-only items. The current paper's Section 9 lists them with the first item reduced (tranches 2 and 3). The Lean statements are quoted with their names.
