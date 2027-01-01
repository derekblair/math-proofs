# Counting minimum-jump extensions is W[1]-hard already at height two

[Tranche 108 PDF](paper.pdf) · [Current TeX](paper.tex) · [Lean](../../lean/MathProofs/HasseJump/Hardness.lean) · [Proof map](../../lean/docs/hasse-jump.md) · [Audit](../../lean/HasseJumpAudit.lean) · [Verification](../../VERIFY-196.md) · [Research note](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md)

**Tranche 108 · PARTIAL · Lean verified on bakkie, kernel replay passed.** The [271-page paper](paper.pdf) proves [completeness for linked guides](#tranche-108) and extends the machine and separator arguments. See the [checks](../../VERIFY-196.md#tranche-108-checks).

**Historical checkpoint, tranche 107 · PARTIAL · Lean verified on bakkie, kernel replay passed.** The [265-page paper](paper.pdf) adds [direct joint reconstruction and a sharp bound for local reads](#tranche-107). See the [checks](../../VERIFY-196.md#tranche-107-checks).

**Historical checkpoint, tranche 106 · PARTIAL · Lean verified on bakkie, kernel replay passed.** The [261-page paper](paper.pdf) adds [a compact directory and two sufficient conditions for the sharper bound](#tranche-106). See the [checks](../../VERIFY-196.md#tranche-106-checks).

**Historical checkpoint, tranche 105 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [256-page paper](paper.pdf) adds [prices for individual masks, first discoveries and several exceptions](#tranche-105). See the [checks](../../VERIFY-196.md#tranche-105-checks).

**Historical checkpoint, tranche 104 · PARTIAL · Lean UNVERIFIED.** The [249-page paper](paper.pdf) adds [exact root sets, fixed arrows and a stronger guide condition](#tranche-104). The [checks](../../VERIFY-196.md#tranche-104-checks) include individual builds of 29 of 30 new modules, 79 finite replays and two byte-identical builds.

**Historical checkpoint, tranche 103 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [244-page paper](paper.pdf) gives [conditioned counts and ranks, guide composition and a criterion for large intersections](#tranche-103). The [checks](../../VERIFY-196.md#tranche-103-checks) cover 18 new modules, 75 finite replays and two byte-identical builds.

**Historical checkpoint, tranche 102 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [236-page paper](paper.pdf) gives [small-bag recovery, bounded prefix weights and two guide criteria](#tranche-102). The [checks](../../VERIFY-196.md#tranche-102-checks) cover 29 new modules, 71 finite replays and two byte-identical builds.

**Historical checkpoint, tranche 101 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [231-page paper](paper.pdf) now gives [executable leaf witnesses, a fixed-fork criterion and an alternative directional algorithm](#tranche-101). The [checks](../../VERIFY-196.md#tranche-101-checks) cover the new Lean proofs, finite comparisons and two byte-identical builds.

**Historical checkpoint, tranche 100 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [227-page paper](paper.pdf) gives [a direct leaf procedure](#tranche-100) deciding all proposed profiles and generating the complete catalogue of root bags. See the [checks](../../VERIFY-196.md#tranche-100-checks).

**Historical checkpoint, tranche 99 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [225-page paper](paper.pdf) now includes the [global linked decomposition and selective recovery](#tranche-99), the two counters and a retained-tree test with arbitrary positive repetitions. See the [checks](../../VERIFY-196.md#tranche-99-checks).

**Historical checkpoint, tranche 98 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [223-page paper](paper.pdf) describes [a guide constructed from the graph](#tranche-98), a residual search with an explicit operation count and an exchange argument at a deficient bag. See the [checks](../../VERIFY-196.md#tranche-98-checks).

**Historical checkpoint, tranche 97 · PARTIAL, Lean verified on nibbles, kernel replay passed.** The [221-page paper](paper.pdf) includes [guide and layout recovery](#tranche-97), a count of the colourings and a characterization of affordable cuts. The [checks](../../VERIFY-196.md#tranche-97-checks) distinguish formal results, finite replays and remaining time bounds.

**Historical checkpoint, tranche 96 · PARTIAL, Lean verified on nibbles, kernel replay passed.** [Five new modules](#tranche-96) prove the two tests of the guide search of [Section 16.2](paper.pdf#page=211) and their success from a layout, the deletion tree of the second test with its node bound, the budget of the two tests, the call bound and the existence of a tree of calls from a layout. The full audit swept 28,382 declarations in 1,295 project modules with only the three standard axioms, and the kernel replayed every object of the library and of the three audit roots over the imported base. The recovery of a usable guide, the linked decomposition, the complete leaf procedures and the end-to-end time bounds remain written arguments, and the unrestricted sharper bound remains open. See the [checks](../../VERIFY-196.md#tranche-96-checks).

**Historical checkpoint, tranche 95 · PARTIAL, Lean verified on nibbles, kernel replay passed.** [Three new modules](#tranche-95) prove the centroid argument of [Lemma 16.4](paper.pdf#page=210), the separation of the two open sides of a covered cut and the branching rule of the second guide test. The full audit swept 28,235 declarations in 1,290 project modules with only the three standard axioms, and the kernel replayed every object of the library and of the three audit roots, first over the imported base and then from an empty environment through `Init`, `Lean` and Mathlib. The guide search itself, the linked decomposition, the complete leaf procedures and the end-to-end time bounds remain written arguments, and the unrestricted sharper bound remains open. See the [checks](../../VERIFY-196.md#tranche-95-checks).

**Historical checkpoint, tranche 94 · PARTIAL, Lean verified.** The whole library, the three audit roots and the drafts of [tranches 88](../../lean/docs/hasse-jump.md#tranche-88)–[93](../../lean/docs/hasse-jump.md#tranche-93) compiled afresh on nibbles with `-M24576` inside the lane's 12 GiB limit. The first compile of 29 drafts failed; the repairs are listed in the [proof map](../../lean/docs/hasse-jump.md#tranche-94-repairs). The new [module](#tranche-94) proves that the selected cuts of [Section 16.1](paper.pdf#page=210) split into the small cuts and one disjoint part per block. The full audit swept 28,149 declarations with only the three standard axioms. The unrestricted sharper bound remains open. See the [checks](../../VERIFY-196.md#tranche-94-checks).

**Historical checkpoint, tranche 93 · PARTIAL.** [Section 16](#tranche-93) of the [217-page paper](paper.pdf#page=208) gives the sharper bound for both optima when large blocks have small interfaces. This includes the parallel arms that obstructed earlier enumeration methods. The unrestricted sharper bound remains open. The eight Lean drafts were **UNVERIFIED** at this checkpoint and compiled in tranche 94. See the [checks](../../VERIFY-196.md#tranche-93-checks).

**Historical checkpoint, tranche 92 · PARTIAL.** [Section 15](#tranche-92) of the [209-page paper](paper.pdf#page=201) counts separators before listing them. The sharper bound for both optima now includes graphs with long induced cycles under a local load bound on a cycle basis with a bounded number of exceptions. The unrestricted sharper bound remains open. The [seven Lean drafts](../../lean/docs/hasse-jump.md#tranche-92) are **UNVERIFIED**. See the [checks](../../VERIFY-196.md#tranche-92-checks).

**Historical checkpoint, tranche 91 · PARTIAL.** The then 202-page paper gave the [sharper time bound for both minima](#tranche-91) when induced cycle lengths are polynomial in the width after the stated reductions. The unrestricted bound remains open. The [29 new Lean drafts](../../lean/docs/hasse-jump.md#tranche-91) are **UNVERIFIED**. See the [checks](../../VERIFY-196.md#tranche-91-checks).

**Historical checkpoint, tranche 90 · PARTIAL.** The then 195-page paper gave an [explicit exact width search](#tranche-90) and recovered both minima without trying extra edges. A third verdict bit checks width optimality. The [ten new Lean drafts](../../lean/docs/hasse-jump.md#tranche-90) are **UNVERIFIED**. See the [checks and limits](../../VERIFY-196.md#tranche-90-checks). Earlier entries describe their respective checkpoints.

**Historical checkpoint, tranche 89 · PARTIAL.** The then 190-page paper gave a [general FPT algorithm for both minima and a fixed-palette hardness reduction](#tranche-89). It also handles arbitrary trees on a bounded core. The [ten Lean drafts](../../lean/docs/hasse-jump.md#tranche-89) are **UNVERIFIED**. See the [checks](../../VERIFY-196.md#tranche-89-checks). Earlier entries refer to their own checkpoints and section numbers.

**Historical checkpoint, tranche 88 · PARTIAL.** The 182-page paper gave [written proofs](#tranche-88) of exact palette discovery for varying grids with a path at a corner and a reduction of simultaneous optimum recovery to tests between consecutive widths. Both general problems were open at this checkpoint. The [23 new Lean modules](../../lean/docs/hasse-jump.md#tranche-88) are **unverified**. See the [checks](../../VERIFY-196.md#tranche-88-checks). Earlier entries describe their own checkpoints and section numbers.

A bump is a consecutive comparable pair in a linear extension. A jump is a consecutive incomparable pair. With Hasse treewidth as parameter, the paper gives an FPT algorithm for finding a minimum-jump list and proves W[1]-hardness for counting optimal lists. The distinction holds even when the optimal bumps in the counting construction are uniquely determined.

Every finite strict order has a two-level lift: a poset of height two on a lower and an upper copy of each element, whose order relates a lower copy to an upper copy when they are copies of one element or when the original element of the upper copy covers that of the lower copy. Lean proves:

* the lift is a strict order of height two for every relation, and every comparability of the lift is a cover;
* an order of the lift has at most one bump per element; the orders with that many bumps are exactly the packed orders, whose private pairs are consecutive, and reading the positions of the lower copies of a packed order recovers exactly the dense position maps that respect the covers of the order;
* so the minimum-jump extensions of the lift are as many as the linear extensions of the order (`minJumpCount_lift`). Every minimum-jump extension of the lift has $\max\{0,n-1\}$ jumps for an original order of $n$ elements, and bumps exactly the private pairs (`jumps_minJumpExts_lift`, `nextOf_minJumpExts_lift`);
* the lift of a relation inside a graph of treedepth at most $d$ has Hasse treedepth at most $2d$ (`treedepthLE_lift`), and the lift of a coded poset is computed in polynomial time in every cost model (`pts_liftCode`, `pts_liftPoset`);
* in every cost model, a computation of the number of minimum-jump extensions of height-two posets in time $f(t)\,(|P|+1)^c$, with $t$ the treedepth of the Hasse diagram, gives a computation of the number of linear extensions of every poset in time $g(\operatorname{td}+h)\,(|P|+1)^{c'}$, so every problem of W[1] is FPT (`fpt_of_w1_of_minJump`; on the tree machine, `fpt_of_w1_of_minJump_tree`). The cost model of the Hasse-treedepth paper of PR #191 is imported unchanged and gains no law.

Since treewidth is bounded by treedepth, the same hardness holds with the treewidth of the Hasse diagram as the parameter. Lean proves this implication in every cost model (`fpt_of_w1_of_minJump_tw`).

A second tranche began the algorithmic side of the note. Lean proves the objective of the note's preorder dynamic programme: the bump arcs of a dense position map are a feasible selection (a selection inside the covers with degrees at most one and a labeling equal on the selected arcs and strictly increasing on the others, `selOf_feasible`); every feasible selection is below the bumps of a linear extension (`feasible_realized`); so the greatest size of a feasible selection is the greatest number of bumps (`exists_feasible_of_maxBumps`, `cardRel_le_maxBumps`). This is the path-block lemma in its labeling form. Two labelings with the same levels on a bag glue (`exists_glue`): the join step of the recurrence. The states of the programme (`State`, `allStates`), its recurrence (`init`, `forgetTab`, `join`, `arcStep`, `nodeTab`, `store`, `run`) and the bridge between its positions and the elements (`cnt_codeL`, `stateOf_mem_allStates`, `codeL_mono`) are in Lean, and the invariant of the tables is stated (`Correct`).

A third tranche proves the programme correct as a procedure. The four steps of the recurrence preserve the invariant of the tables (`init_correct`, `forgetTab_correct`, `arcStep_correct`, `join_correct`); the table at every position of a schedule of an elimination forest is correct for the arcs introduced in its tree (`store_correct`); and the programme's value on a schedule of an elimination forest of the covers of a finite strict order is the greatest number of bumps of a linear extension:

```lean
theorem HasseJump.run_eq_maxBumps {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S) (v0 : V) :
    run allStates (coversB lt) v0 S = maxBumps (R := lt) univ
```

The audit restates `store_correct`, `run_eq_maxSel` and `run_eq_maxBumps`, and proves the hypotheses of the last on six small schedules, so that the values the programme computes there (2, 0, 1, 1, 2, 3) are the greatest numbers of bumps of the three-chain, the antichain, the V, the three-star, the diamond and the four-chain. A fourth tranche bounds the number of states and the running time. A bag of `b` positions has at most `b^b 4^b` states (`length_allStates_le`), and every table on a schedule whose vertices have at most `d` ancestors has at most `(d+1)^(d+1) 4^(d+1)` entries (`length_store_le`). The programme on a coded input (the rows of the covers and a schedule of an elimination forest, as numbers), with its universes of states computed, is the greatest number of bumps (`runSched_eq_maxBumps`) and in every cost model runs in at most `C ((Q (d+2) + 1)(s+1))^E` steps, `Q (d+2) = (d+6)^(2d+8)`, where `d` is the depth of the schedule and `s` the size of the input (`runSched_time`); it is FPT in that depth (`fpt_runSched`). The audit evaluates it on the coded four-chain (value 3) and proves that instance of the theorem.

Tranche 5 proves that a rooted decomposition of width at most `t` and height at most `h` gives a schedule with at most `h(t+1)` positions per bag. The execution bound on the resulting input still depends on height and excludes preprocessing (`run_of_decomposition`). Doubling bags proves the direct lift bound `2t+1` (`tw_liftCode`).

The automatic algorithm now starts with the order matrix. Its running time includes the search for a schedule and recovery of an optimal list. The [proof map](../../lean/docs/hasse-jump.md#tranche-108) and the paper’s closing section explain which results require a decision machine, which count selected subsets and which lower bounds assume ETH.

## Lean statement

```lean
import MathProofs.HasseJump

open HasseJump HasseTreedepth Param in
example (M : CostModel)
    (hmin : FPTComputable M heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    ∀ P, W1 M P → FPT M P :=
  fpt_of_w1 M (fpt_of_w1_of_minJump M hmin)
```

## Rebuilding the paper

On an authorized build host with Tectonic 0.17.0 and its cached bundle, set `S` to a fresh absolute scratch directory. Compare two renders of the current source, inspect the logs and PDF, then refresh the tracked PDF and hashes together.

```bash
set -euo pipefail
src="$PWD"
export SOURCE_DATE_EPOCH=1797907200
export FONTCONFIG_FILE="$S/fonts.conf"
printf '%s\n' '<fontconfig/>' > "$FONTCONFIG_FILE"
for run in one two; do
  mkdir "$S/$run"
  (cd "$src" && tectonic --only-cached --untrusted --keep-logs --outdir "$S/$run" paper.tex)
  pdfinfo "$S/$run/paper.pdf" > /dev/null
done
cmp "$S/one/paper.pdf" "$S/two/paper.pdf"
sha256sum "$src/paper.tex" "$S/one/paper.pdf"
```

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) (tranche 108) | `2a0fd146bba7447a5800156122eadc2fa607f3ab5e133228635562a584076e0b` |
| [paper.pdf](paper.pdf) (tranche 108) | `83cea9a9e08714580099ba4369068291aac2ba8c2d8fce714b864c405e509545` |
| [paper.tex](paper.tex) (tranche 107) | `5792dc0f32db530741fe61b9f142ccffb316462a9eb1a9900220f0a6f9ce03fa` |
| [paper.pdf](paper.pdf) (tranche 107) | `1033af3425291930a339de58031fdd53d1a212598e1e82501badab4860f36f9f` |
| [paper.tex](paper.tex) (tranche 106) | `db810bef018d6c729b2c595eb790de20293b6f03895fef0010aeaad6403a4202` |
| [paper.pdf](paper.pdf) (tranche 106) | `0517821213dcc71e96a2bfac500b662a10f132c4eda545d21842d908667d42b8` |
| [paper.tex](paper.tex) (tranche 105) | `12a6ac2d5e9fa3079d0a3b6041f00419e8476a40787b79d94c810cf062b27075` |
| [paper.pdf](paper.pdf) (tranche 105) | `d798223f47339a3b3fbc9b240759fbf7f43ca0c8353a2ad848742e3a9c6119da` |

## Citation

```bibtex
@misc{mathproofs2026minjumphard,
  author = {{Math Proofs project}},
  title = {Counting minimum-jump extensions is {W[1]}-hard already at height two},
  year = {2027},
  note = {Preprint, 1 January 2027, tranche 108, math-proofs PR \#196},
  url = {https://github.com/derekblair/math-proofs/pull/196}
}
```


## Path blocks and weights (tranche 6)

For a subset of covers, `path_block` in `MathProofs.HasseJump.Contraction` characterizes simultaneous realization by the degree bounds and acyclicity of the contracted digraph. The blocks include isolated vertices. `feasible_iff_realized` permits extra bumps, and `labels_iff_rat` relates natural and rational levels. For natural weights, `weighted_optimum` gives an extension whose bump set maximizes both objectives. At tranche 6 the programme and its cost bound concerned the unweighted value.

## Computing the covers (tranche 7)

Given the order matrix and a valid schedule of depth d, `runOrder` computes the greatest number of bumps, including on the empty order. Its time bound in every cost model is `C ((Q(d+2)+1)(n+1))^E` for n vertices. This includes cover extraction and state generation. Constructing the schedule remains outside the bound.

## Tranche 8

`HasseJump.runAutomatic` (in namespace `HasseJump`, file `Automatic.lean`) computes the maximum bump count from the order alone. The polynomial-time chain schedule can have depth n−1. `Validation.lean` checks arbitrary supplied parent maps and schedules. `Witness.lean` finds a weighted optimal extension by permutation search and bounds accumulator size. At tranche 8 the weighted table algorithm, table reconstruction and width-only runtime were open.

`Cancellation.lean` proves the signed source-batch identity and `signed_count` on finite families. `Ranking.lean` proves `decision_inverse` and `cover_separates` for ranking by conditional counts. The signed treewidth algorithm remains open. `Treewidth.lean` adds `pw_liftCode` with bound 2t+1. In `StarLift.lean`, `star_modulator_lift` doubles a supplied deletion set to stars, leaving a forest of component diameter at most five.


## Weighted tables and recovery (tranche 9)

`weightedRun_optimal` proves that the scheduled recurrence maximizes natural bump weight. Unit weights give the original programme. `recoverBumps_correct` reads the exact bump set of an optimal extension from one run with refined weights. `weightedStore_bits` bounds stored scores and `runs_bestSum_bits` costs addition and maximization on filtered pairs. At tranche 9 the binary runtime, vertex recovery and validation cost were open.

`meetsAll_iff` recognizes feasible requests by maximizing intersection. `optimalTest_iff`, `signed_optimal` and `rank_optimal` connect the weighted optimum to membership, signed counts and ranking for supplied families. `coded_modulator` transfers the deletion theorem to the coded lift, and `pts_liftWithDeletion` costs the matrix and doubled list together.


## Binary recovery on a supplied schedule (tranche 10)

In namespace `HasseJump.Binary`, `answer_correct` and `answer_time` concern the same executable function. Given a coded order, a valid schedule and a binary matrix, `answer` returns the row-major bump vector of a maximum-weight extension in time at most C ((Q(d+2)+1)(s+1))^E. Here d counts strict ancestors and s includes the weights. Scores are Boolean lists in increasing order of significance. Missing matrix cells default to zero.

`Binary` and `BinaryCost` implement and cost the simultaneous comparison and addition scan. `BinaryTable`, `BinaryRun` and `BinaryRecovery` transfer the four operations, schedule and priority bits to this representation. `BinaryBounds`, `BinaryNode` and `BinarySchedule` control padding and bound the complete machine on explicit universes. `BinaryOrder` includes input preparation and universe generation. `BinaryCorrect` transfers the result back to finite vertices, including the empty order. At tranche 10 validation cost, efficient vertex-list realization and a width-only bound were open.


## Vertex lists and supplied decompositions (tranche 11)

`Binary.vertices_correct` and `vertices_time` extend binary recovery to an optimal vertex list. `Refinement`, `Realization`, `RealizationCost` and `VertexOrder` implement and prove the two stable partition passes. The first orders strict predecessors. The second makes the selected chains contiguous using reverse arcs and reachability. `Certificate.test_eq` and `pts_test` separately prove validation and its polynomial cost for encoded schedules and parent maps.

`ForestSchedule`, `BuildSchedule`, `ScheduleCost` and `FromBags` construct the forest and schedule from supplied highest bags, bag identifiers and the bag parent matrix. `ForestSchedule.solve_correct` and `solve_time` include construction and vertex recovery with depth bounded by max(h(t+1)−1,0). Finding the decomposition and eliminating height from the time bound remain open.

## Binary recovery from a width bound (Theorem 11.16)

[Transfer.run](../../lean/MathProofs/HasseJump/Transfer.lean) takes a coded order, a width bound and a binary weight matrix. Under the width promise, it constructs a binary schedule by terminal cuts and returns an optimal vertex list. No decomposition is supplied. The paper gives separate cost bounds for one separator search, routing, padded leaf evaluation and child transfer, and vertex reconstruction. Tranche 21 adds costs for forming the child regions and bounds retained tables. Tranche 22 describes how to combine these operations with a stack.

## Tranche 23 drafts

[TraversalCost](../../lean/MathProofs/HasseJump/TraversalCost.lean) targets an optimal vertex list in time `C ((Q(5(t+1)+2)+1)(n+D+1))^E`, with `D` the raw weight code size. The input promises successful splits for the guess `t`. Every valid width bound suffices. Terminal search and table evaluation share one fold. [ScheduleSearch](../../lean/MathProofs/HasseJump/ScheduleSearch.lean) tries guesses starting at zero and uses the first success to return an optimal extension from the order and weights alone. The tranche 23 time bound excludes the guess tests. Exact width determination and returning an explicit decomposition lie outside this statement.

[SignedBags](../../lean/MathProofs/HasseJump/SignedBags.lean) treats join, pin insertion and forgetting for fixed orders. [SixCycle](../../lean/MathProofs/HasseJump/SixCycle.lean) and [SixCycleWidth](../../lean/MathProofs/HasseJump/SixCycleWidth.lean) target the objective and a width bound of `max(2t+1,7)`. The [proof map](../../lean/docs/hasse-jump.md#tranche-23-drafts) identifies the remaining steps.

## Tranche 24 drafts

[GuessCheck](../../lean/MathProofs/HasseJump/GuessCheck.lean) tests a guess in at most 2n+1 stack steps. A failure anywhere discards all pending work. [SeekCost](../../lean/MathProofs/HasseJump/SeekCost.lean) and [GuessCost](../../lean/MathProofs/HasseJump/GuessCost.lean) charge all trials, including unary padding and repeated tests of the first successful guess. The proof uses the actual Hasse treewidth w only to bound the computation.

[AutomaticCost](../../lean/MathProofs/HasseJump/AutomaticCost.lean) targets the running time `C ((u+1)(n+D+1))^E` for the same weighted vertex list as `automatic_correct`, where `u = (5w+11)^(10w+18)` and D is the raw weight code size. [JumpResult](../../lean/MathProofs/HasseJump/JumpResult.lean) returns the unweighted optimum and a witnessing extension in proposed time `C ((w+2)^(73(w+1)) (n+1))^E`. This includes construction of unit weights and the final scan. Exact width computation and output of a decomposition are separate questions. See the [proof map](../../lean/docs/hasse-jump.md#tranche-24-drafts).

## Tranche 25 drafts

[ModulatorReduction](../../lean/MathProofs/HasseJump/ModulatorReduction.lean) asks one counting question on a height-two order with the optimum supplied. Every even index must be followed by its odd partner in each optimum. Deleting the supplied 2K indices leaves a forest with component diameters at most five. An FPT counter for these queries gives an FPT counter for extensions of orders supplied with K deletions to stars. The source hardness theorem from #194 remains open in this development.

[SignedDecisions](../../lean/MathProofs/HasseJump/SignedDecisions.lean) uses the nonnegative parts of integer weights to find the greatest possible score of a required subset. The original weights determine membership at that level. The signed sum specifies every prefix count. [PrefixRank](../../lean/MathProofs/HasseJump/PrefixRank.lean) uses those counts to rank optimal subsets and return their incidence vectors. Efficient evaluation on bags remains open.

[SixCycleTime](../../lean/MathProofs/HasseJump/SixCycleTime.lean) transfers a hypothetical faster jump algorithm to Directed Feedback Vertex Set. The draft charges the coded construction, one call on the height-two order and the final subtraction. Its lower bound assumes the source lower bound in the same cost model. The [proof map](../../lean/docs/hasse-jump.md#tranche-25-drafts) gives the definitions and scope.

## Tranche 26 drafts

[CliqueOrient](../../lean/MathProofs/HasseJump/CliqueOrient.lean) takes an order and an undirected k-expression of length L for its cover graph. The proposed output presents the directed covers with 4k labels and at most L(4k+1)² instructions. Each label stores the original name, a child palette and one bit for an outgoing cover beyond the cut. The [cut tree](../../lean/MathProofs/HasseJump/CliqueShape.lean) is preserved.

[CliqueAnnotation](../../lean/MathProofs/HasseJump/CliqueAnnotation.lean) uses the incoming and outgoing flags at each leaf and two matrices of label pairs at each union. These questions distinguish required subsets even in a directed presentation with redundant arcs. [CliqueIndex](../../lean/MathProofs/HasseJump/CliqueIndex.lean) uses signed prefix counts to index the optimal subsets in this order. Its reference sum is exhaustive. The [proof map](../../lean/docs/hasse-jump.md#tranche-26-drafts) describes the open costs and algorithms.

## Tranche 27 drafts

[SixCycleWidth](../../lean/MathProofs/HasseJump/SixCycleWidth.lean) doubles the source bags and attaches four bags of size three per arc. The width stays at most 2t+1. When t is zero there are no arcs. [SixCycleWitness](../../lean/MathProofs/HasseJump/SixCycleWitness.lean) projects optimal extensions onto all maximum induced DAGs. The excess size of the deletion set read from any extension is at most its excess number of jumps.

[SixCycleOrder](../../lean/MathProofs/HasseJump/SixCycleOrder.lean) charges the extraction of a minimum deletion list from a returned optimal extension. [SixCycleExponent](../../lean/MathProofs/HasseJump/SixCycleExponent.lean) restates the conditional lower bounds for the value and for the list with a binary exponent and integer logarithms. The source implication from ETH remains outside the library. See the [draft proof map](../../lean/docs/hasse-jump.md#tranche-27-drafts).

## Tranche 28 drafts

[ThinGraph](../../lean/MathProofs/HasseJump/ThinGraph.lean) uses a row vertex per row, q+1 ordered marks and two local vertices per row in each thin set. An induced DAG meets the upper bound 2q+1+2m precisely when all m sets can be hit. [ThinDecision](../../lean/MathProofs/HasseJump/ThinDecision.lean) gives a test on the jump number and reads a hitting word from any optimal extension on a yes-instance.

[ThinPath](../../lean/MathProofs/HasseJump/ThinPath.lean) gives Hasse treewidth at most 8q+1 and pathwidth at most 8q+5. [ThinExpression](../../lean/MathProofs/HasseJump/ThinExpression.lean) constructs a linear expression on 8q+7 labels of length at most (N+1)² for N target vertices. Reading the same links symmetrically presents the undirected cover graph. [ThinBounds](../../lean/MathProofs/HasseJump/ThinBounds.lean) tracks the polynomial size and the exponent assuming polynomial overhead. See the [proof map](../../lean/docs/hasse-jump.md#tranche-28-drafts) and [finite checks](../../VERIFY-196.md#tranche-28).

## Tranche 29 drafts

**PARTIAL and UNVERIFIED.** The [proof map](../../lean/docs/hasse-jump.md#tranche-29-drafts) follows the new signed recurrence on the separator schedule chosen by the optimizer. For a bag of size b and n vertices the conditioned size histogram uses at most (n+1)b^b 4^b rows. [RankQueries](../../lean/MathProofs/HasseJump/RankQueries.lean) also counts optimal required subsets with arbitrary integer weights and uses the counts to rank and recover their incidence vectors. One subset counts once even when many extensions realize it.

The optimum counter uses at most b^b 4^b rows. Unconditioned numerical optimization with negative weights clipped to zero chooses the score at each state. The signed table uses the original weights and keeps the chosen score even when its coefficient vanishes. For example, a single negative cover makes the empty subset the only winner. Requiring that cover leaves zero winners despite both subsets having clipped score zero.

The [finite replay and source checks](../../VERIFY-196.md#tranche-29-checks) leave the Lean proofs and PDF pending on bakkie. The binary time estimate for the signed algorithms is a written argument.

## Tranche 30 drafts

**PARTIAL and UNVERIFIED.** Given a directed k-expression for the covers, [ExtremaAnswer](../../lean/MathProofs/HasseJump/ExtremaAnswer.lean) counts feasible required subsets by size. The largest size with a positive count gives the maximum number of bumps and hence the jump number. An undirected expression and the order suffice via the earlier conversion to 4k colours.

Each occupied colour contributes two ranks. For a fresh complete rectangle of covers only the greatest source and least target can tie. Equality is possible precisely when the two attaining vertices are unique and the corresponding outgoing and incoming slots are free. A tie adds one arc, closes those two slots and changes the sign. The recurrence counts each cover at the highest link that supplies it, even if recolouring causes later rectangles to overlap earlier ones.

The [proof map](../../lean/docs/hasse-jump.md#tranche-30-drafts) gives the signed product and finite row bounds. The [replay](../../VERIFY-196.md#tranche-30-checks) includes exact intermediate sums on small orders and six larger examples. These drafts assume the actual covers. The machine time estimate is written only. Finding an expression, handling redundant DAG arcs in a fast algorithm and the bakkie verification remain open.

## Tranche 31 drafts

**PARTIAL and UNVERIFIED.** A directed expression for a DAG can contain redundant arcs. On a three-chain the shortcut would prevent the signed recurrence from selecting both true covers. [DagAnswer](../../lean/MathProofs/HasseJump/DagAnswer.lean) first computes strict reachability and converts the syntax to exact covers. The draft uses $p=3k4^k$ colours and at most $L(1+\min(n,p))^2$ nodes for a $k$-expression of length $L$ on $n$ vertices. The cut tree and linearity are preserved.

[SlotWitness](../../lean/MathProofs/HasseJump/SlotWitness.lean) uses two bits per vertex to rank and recover feasible required subsets of any fixed size. Attach private leaves at slots mentioned in a prefix, then use interpolation of ordinary signed histograms to count its completions. The queries need two additional colours. At the largest size, index zero gives a minimum-jump vertex list. Different extensions realizing the same subset still contribute just one index.

The [proof map](../../lean/docs/hasse-jump.md#tranche-31-drafts) and [replays](../../VERIFY-196.md#tranche-31-checks) cover the construction and the finite checks. The machine time argument is written only. The drafts assume a supplied expression and the new indexing algorithm uses cardinality.

## Tranche 32 drafts

**PARTIAL and UNVERIFIED.** Suppose the incoming and outgoing bits of a feasible required subset are given in vertex order. [SlotMachine](../../lean/MathProofs/HasseJump/SlotMachine.lean) computes the covers, decodes the bits into an arc matrix and returns a vertex list by stable refinement. The proposed time bound is $C(n+1)^e$ in every cost model for words of length at most $2n$.

[SlotCorrect](../../lean/MathProofs/HasseJump/SlotCorrect.lean) relates this computation to the preceding indexing procedure. At maximum cardinality a valid index gives a minimum-jump list. Computing the word from an expression and index remains outside this bound. The [proof map](../../lean/docs/hasse-jump.md#tranche-32-drafts) describes the hypotheses and the [verification record](../../VERIFY-196.md#tranche-32-checks) reports the finite checks.

## Tranche 33 drafts

**PARTIAL and UNVERIFIED.** [BinaryIndex](../../lean/MathProofs/HasseJump/BinaryIndex.lean) keeps the first index of the current prefix interval as a binary integer. Adding the number of completions of the zero child gives the first index of the one child. An index on that boundary goes right, including when the zero child is empty.

[BinaryIndexCost](../../lean/MathProofs/HasseJump/BinaryIndexCost.lean) charges one call per decision. If each binary prefix count costs at most $T(x)$ on coded input $x$, ranking and unranking take at most $2nT(x)$ steps plus polynomial overhead. [SlotBinary](../../lean/MathProofs/HasseJump/SlotBinary.lean) includes recovery of an optimal vertex list at a valid maximum-size index, given polynomial access to the order matrix and index. The bound assumes the entire binary reply, including any work needed to determine the requested size. Implementing the signed tables and interpolation in the cost model remains open.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-33-drafts) and [finite checks](../../VERIFY-196.md#tranche-33-checks).

## Tranche 34 drafts

**PARTIAL and UNVERIFIED.** A signed table can contain large terms that cancel. If a program of sums of products computes the signed coefficients, [the evaluator](../../lean/MathProofs/HasseJump/CountProgram.lean) can keep just the low $2n+1$ bits of each cell. The final answer counts a family of feasible subsets, each identified by $2n$ incoming and outgoing flags. This gives the precision bound even if a single intermediate value exceeds the modulus.

[CountOutput](../../lean/MathProofs/HasseJump/CountOutput.lean) applies this argument to conditioned maximum-score counts on the separator schedule and to individual size classes on a nonempty ranked directed expression. [CountIndex](../../lean/MathProofs/HasseJump/CountIndex.lean) ranks and recovers the decision matrices of maximum-score required subsets. It charges one program generation and one evaluation for each of $n^2$ decisions. Building the programs, computing exact score comparisons and supplying the row tests still require separate bounds. The modular argument does not handle division in interpolation.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-34-drafts) and [finite checks](../../VERIFY-196.md#tranche-34-checks).

## Tranche 35 drafts

**PARTIAL and UNVERIFIED.** [CountSchedule](../../lean/MathProofs/HasseJump/CountSchedule.lean) constructs the program and root flags for any decision list on ordered pairs. It uses the numerical optimizer to select the row keys, then emits the products contributing to each key. Saving a coefficient and its negative makes either sign available to later joins. Even a row whose contributions cancel receives both cells.

For $n$ vertices and Hasse treewidth $w$, let $k=5(w+1)+1$ and $A=(k+1)^k4^k$. [CountLimits](../../lean/MathProofs/HasseJump/CountLimits.lean) bounds the program by $2(2n+1)A$ instructions of at most $A^3+A+1$ products each. [CountJobCost](../../lean/MathProofs/HasseJump/CountJobCost.lean) includes the addresses, flags and vertex count in the code size. Ranking and recovery still assume a machine that generates this job at each prefix. The [proof map](../../lean/docs/hasse-jump.md#tranche-35-drafts) and [replay results](../../VERIFY-196.md#tranche-35-checks) give the scope and evidence.

## Tranche 36 drafts

**PARTIAL and UNVERIFIED.** Fix an order and integer weights. The [template](../../lean/MathProofs/HasseJump/CountTemplate.lean) records which prefix bits permit each tip product. A rejected product disappears, but even an empty instruction keeps its place. This preserves the addresses at every join. One more mask at the root rules out a true decision on a noncover.

The [indexer](../../lean/MathProofs/HasseJump/CountTemplateWidth.lean) ranks optimal required subsets and recovers their decision matrices. Given the template and argument word $u$, the draft time bound for either direction is $C((w+2)^{73(w+1)}(n+|u|+1))^e$ at Hasse treewidth $w$. On the original input the cost of preparing the template enters once. Bounding that cost, including exact score comparisons, remains open.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-36-drafts) and [finite checks](../../VERIFY-196.md#tranche-36-checks).

## Tranche 37 drafts

**PARTIAL and UNVERIFIED.** During a single traversal, [the recorder](../../lean/MathProofs/HasseJump/CountTrace.lean) saves each completed numerical table. [The generator](../../lean/MathProofs/HasseJump/CountTargetInput.lean) returns the ordered bags, routed tip bits and numerical targets, together with the root mask and flags. It compares scores numerically, so extra high zero bits do not create new rows. The [time bound](../../lean/MathProofs/HasseJump/CountTargetCost.lean) is $C((w+2)^{73(w+1)}(n+|W|+1))^e$ including schedule search, where $W$ encodes signs and binary magnitudes.

For a target on a bag with distinct vertices, [the code determines the only candidate order](../../lean/MathProofs/HasseJump/CountTargetOrder.lean). A tip can contribute at most one product and a fork at most one per pair of child rows. This stage left the cost of constructing signed instructions with the original weights and local masks open. See the [proof map](../../lean/docs/hasse-jump.md#tranche-37-drafts) and [finite checks](../../VERIFY-196.md#tranche-37-checks).

## Tranche 38 drafts

**PARTIAL and UNVERIFIED.** The [signed emitter](../../lean/MathProofs/HasseJump/CountEmission.lean) fills in the program for the numerical targets. At a tip, a selected arc of weight $-3$ contributes zero to the clipped score but prevents equality with the original score. A negative sign on a zero magnitude passes the test. At a fork, two ordered scans enforce agreement on common vertices and add the child scores in binary. A postorder stack assigns separate offsets even to identical child tables. The [correctness draft](../../lean/MathProofs/HasseJump/CountEmissionSpec.lean) identifies the resulting program, masks and root flags with the earlier mathematical construction.

The [cost draft](../../lean/MathProofs/HasseJump/CountPreparationTime.lean) starts with the order on $n$ vertices, signed binary weights $W$ and a query $u$. It charges schedule search, program construction and either a prefix count or one direction of indexing. At Hasse treewidth $w$ the proposed bound is $C((w+2)^{73(w+1)}(n+|W|+|u|+1))^e$. The empty prefix counts distinct maximum-score feasible required subsets. Two incomparable vertices have just one such subset, the empty set, even though they have two optimal extensions. The next tranche handles all scores. See the [proof map](../../lean/docs/hasse-jump.md#tranche-38-drafts) and [finite checks](../../VERIFY-196.md#tranche-38-checks).

## Tranche 39 drafts

**PARTIAL and UNVERIFIED.** The [window compiler](../../lean/MathProofs/HasseJump/CountWindowRun.lean) keeps a row for each state and each score in a finite spanning set $H$. It takes the original signed weights. On a two-element chain whose cover has weight $-2$, both the empty set and the singleton are feasible. In score order from $-2$ to $2$ the histogram is $(1,0,1,0,0)$. There is only one linear extension.

For each prefix the [histogram](../../lean/MathProofs/HasseJump/CountHistogram.lean) computes one memory and reads all requested scores in order. Repeated entries are allowed. Each column supports ranking and recovery of the subsets in that bin. Unit weights give counts for sizes $0$ through $n$. A signed input can use the full interval bounded by the sum of absolute weights, which can be exponentially large in the binary input size.

The [sparse version](../../lean/MathProofs/HasseJump/CountWindowSparse.lean) takes either zero or one weight from each matrix row and keeps distinct sums. This gives the smallest window satisfying the recurrence's spanning hypothesis. A matrix with just one nonzero entry $-2^{101}$ needs only two internal scores. The window can still contain unattainable scores and can be exponentially large in the worst case.

The [time bound](../../lean/MathProofs/HasseJump/CountWindowTime.lean) for a prepared program is $C((w+2)^{73(w+1)}(n+|H|+m+|u|+1))^e$ for Hasse treewidth $w$, $m$ requests and query argument $u$. The machine cost of generating the full program is open. See the [proof map](../../lean/docs/hasse-jump.md#tranche-39-drafts), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_window_replay.py) and [finite checks](../../VERIFY-196.md#tranche-39-checks).

## Tranche 40 drafts

Changing the weights of noncovers preserves the scores of all feasible required subsets. [Setting those weights to zero](../../lean/MathProofs/HasseJump/CountCoverScores.lean) gives the least spanning window among all completions of the cover weights. It consists of the scores of cover subsets with outdegree at most one. On an antichain with powers of two on the diagonal this reduces $2^n$ scores to one. A chain with different powers of two on its covers still needs $2^{n-1}$ scores. Two unit covers with a common head show why an internal score can have count zero.

The [binary generator](../../lean/MathProofs/HasseJump/CountSparseRun.lean) keeps a pair of words per signed score. Since every unprocessed row offers zero, each partial list has at most the final number $h$ of distinct scores. The [ordered list](../../lean/MathProofs/HasseJump/CountScoreOrder.lean) takes polynomial time in $n+|W|+h$ for signed input $W$. For requests $Z$, [preparing the ordered rows and root flags](../../lean/MathProofs/HasseJump/CountCatalogTime.lean) on the automatic schedule takes at most $C((w+2)^{73(w+1)}(n+|W|+h+|Z|+1))^e$ steps in the draft, with encoded sizes for $W,Z$ and Hasse treewidth $w$.

This stage left emission and assembly of the full signed arithmetic program as a hypothesis for the cost bound. See the [proof map](../../lean/docs/hasse-jump.md#tranche-40-drafts), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-40-replays) and [checks](../../VERIFY-196.md#tranche-40-checks).

## Tranche 41 drafts

**PARTIAL and UNVERIFIED.** On a two-element chain with cover weight $-2$, the requests $(-2,0,-2,1)$ give counts $(1,1,1,0)$. Requiring the cover changes the counts to $(1,0,1,0)$. The [full compiler](../../lean/MathProofs/HasseJump/CountWindowEmission.lean) checks comparisons, tied degrees, state bits and signed weight at each tip. It tests the sum of the child scores at a fork, then reuses the earlier state and sign calculation on the matching pair. Every row retains both addresses even when its sum is empty.

The [query draft](../../lean/MathProofs/HasseJump/CountWindowQuery.lean) bounds the time from binary input through packet construction and a prefix histogram, ranking or recovery by
$$C\big((w+2)^{73(w+1)}(n+|W|+h+|Z|+|u|+1)\big)^e.$$
Here $w$ is Hasse treewidth, $W$ is the signed binary input, $Z$ is the list of score requests, and $u$ is the query argument. The parameter $h$ counts distinct scores of cover subsets with at most one arc leaving each vertex. The [spectrum](../../lean/MathProofs/HasseJump/CountWindowSpectrum.lean) returns these scores in order with their counts and needs no request list. A zero count is possible. The list can be exponentially long. Counts and indices refer to distinct feasible required subsets, each of which can have multiple realizing extensions.

For [queries by size](../../lean/MathProofs/HasseJump/CountWindowSizes.lean), the order supplies everything except the query argument. With unit weights there are at most $n+1$ internal scores. The compiler requests every size from zero through $n$, including missing ones. On the two-element chain the answer is $(1,1,0)$. The proposed time bound for a histogram or either direction of indexing becomes $C((w+2)^{73(w+1)}(n+|u|+1))^e$.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-41-drafts), [finite replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-41-replay) and [checks](../../VERIFY-196.md#tranche-41-checks).

## Tranche 42 drafts

The [compiler](../../lean/MathProofs/HasseJump/ExtremaAssembly.lean) assigns two addresses to every extrema key of a supplied directed expression. The [packet](../../lean/MathProofs/HasseJump/ExtremaPacket.lean) stores a program and a list of root addresses with their degrees. From one evaluation, [report](../../lean/MathProofs/HasseJump/ExtremaOptimum.lean) returns all $n+1$ counts of distinct feasible required subsets and the jump number for a presentation of the covers.

With $k$ colours and $L$ nodes, the [size and evaluation bounds](../../lean/MathProofs/HasseJump/ExtremaPacketCost.lean) are polynomial in $n+L+(2k+1)^{2k}2^{2k}+(4k+1)^{4k}$. The [slot query](../../lean/MathProofs/HasseJump/SlotPackets.lean) uses one histogram per pair of leaf multiplicities, shared across all evaluation points. Its [machine bound](../../lean/MathProofs/HasseJump/SlotPacketCost.lean) covers evaluating the prepared grid. The costs of building packets from coded syntax and performing rational interpolation remain open. See the [proof map](../../lean/docs/hasse-jump.md#tranche-42-drafts), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-42-replay) and [checks](../../VERIFY-196.md#tranche-42-checks).

## Tranche 43 drafts

The [packed evaluation](../../lean/MathProofs/HasseJump/SlotPackedValue.lean) reads each polynomial in the private-leaf grid at $B=2^{2n+1}$. The two multiplicity tests select exactly the required subsets satisfying the slot decisions. The result is a single integer whose base-$B$ digits are their counts by size. Some augmented coefficients exceed $B$, so only the final integer can be split into fields.

The [machine](../../lean/MathProofs/HasseJump/SlotPackedArithmetic.lean) clears the denominators, evaluates signed products and sums at a bounded width and divides once. Its [time bound](../../lean/MathProofs/HasseJump/SlotPackedCost.lean) uses the same parameter as the prepared grid in tranche 42. [Both directions of indexing and optimal vertex recovery](../../lean/MathProofs/HasseJump/SlotPackedWalk.lean) now assume a generator for the grid and column for each prefix. Constructing those grids from coded expressions remains open. See the [proof map](../../lean/docs/hasse-jump.md#tranche-43-drafts), [finite replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-43-replay) and [verification notes](../../VERIFY-196.md#tranche-43).

## Tranche 44 drafts

Given a named directed expression for the covers, the [prefix reader](../../lean/MathProofs/HasseJump/SlotPrefixMask.lean) uses two positions per vertex, incoming first. If it reads $u$ zeroes and $v$ ones, the [grid](../../lean/MathProofs/HasseJump/SlotSyntaxGrid.lean) has $(u+1)(v+1)$ cells. Cell $(a,b)$ adds $au+bv$ private vertices, four instructions apiece, using two extra colours. A [backward pass](../../lean/MathProofs/HasseJump/SlotShadowSpec.lean) drops links whose arcs will be supplied later. Every retained link then inserts only fresh arcs.

The corner $(0,0)$ always gives the original histogram. On the cover $0\to1$, the prefix `010` requires an outgoing arc at 0 but forbids an incoming arc at 1. Every conditioned count vanishes. The corner still gives $(1,1,0)$, so [the walk](../../lean/MathProofs/HasseJump/SlotSyntaxWalk.lean) can ask for the global optimum at degree one even on this branch.

The [remaining hypothesis](../../lean/MathProofs/HasseJump/SlotSyntaxCompiler.lean) concerns one anonymous, irredundant expression admitting a strict ranking. If producing its numerical packet has time and output size polynomial in input size plus $g(r)$ for palette bound $r$, then conditioned counts, indexing and optimal vertex recovery have polynomial bounds in $|x|+g(k+2)$ from the supplied expression and query data. The counts distinguish feasible required subsets. Several extensions can realize one subset. See the [proof map](../../lean/docs/hasse-jump.md#tranche-44-drafts), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-44-replay) and [checks](../../VERIFY-196.md#tranche-44-checks).

## Tranche 45 drafts

In a union of two subexpressions the children may use identical colours. The [reverse scan](../../lean/MathProofs/HasseJump/SlotBanks.lean) labels the children with different bits. The [forward scan](../../lean/MathProofs/HasseJump/SlotCompile.lean) can then regenerate each child's row addresses from its occupied colours and the length of the program before that child wrote its block. The program stores a value and its negative for every row. Every product refers to previously written values on a valid tape.

For palette bound $r$, write $R=(2r+1)^{2r}2^{2r}$ and $J=(4r+1)^{4r}$. With $n$ singleton leaves, each node contributes at most $2R(n+1)$ lines. The [packet size](../../lean/MathProofs/HasseJump/SlotCompilerCost.lean) is polynomial in the coded input size plus $R+J$. The [time bound](../../lean/MathProofs/HasseJump/SlotCompilerTime.lean) assumes that one instruction can produce its block in time and output size polynomial in its request size plus $R+J$. At tranche 45 the local enumeration algorithm had only a written argument. The Lean specification uses classical finite sets.

The output counts distinct feasible required subsets by size. For a sink with two incoming covers, requiring the incoming slot gives two choices of a singleton. Forbidding that slot leaves only the empty subset. The [finite replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-45-replay) checks both possibilities. See the [proof map](../../lean/docs/hasse-jump.md#tranche-45-drafts) and [verification record](../../VERIFY-196.md#tranche-45).

## Tranche 46 drafts

On two tokens there are three possible rank vectors, $(0,0)$, $(0,1)$ and $(1,0)$. Each token carries a free bit, giving twelve rows at each degree. The [numerical catalogue](../../lean/MathProofs/HasseJump/SlotDigits.lean) accepts a rank exactly when it counts the distinct smaller ranks in the vector. The same test generates the joint orders without free bits. Distinct joint orders can contribute the same signed product. Each occurrence counts.

For $g(r)=(2r+1)^{2r}2^{2r}+(4r+1)^{4r}$, the [local bound](../../lean/MathProofs/HasseJump/SlotRulesTime.lean) charges time and output size polynomial in the request size plus $g(r)$. The draft constructs the padding it uses. On a supplied directed $k$-expression for the covers, the [anonymous calculation](../../lean/MathProofs/HasseJump/SlotExpressionTime.lean) produces the histogram and jump number using $g(k)$. Conditioned counts, ranking or unranking, and optimal vertex recovery use $g(k+2)$ for the private leaves. Recovery also requires the order matrix and a valid optimal index.

The machine statements use the existing cost model. The semantic specification retains classical choices. The input includes the expression, and the indices distinguish feasible required subsets even when one subset has several realizing extensions. Expression finding and the costs of converting other input formats remain open. See the [proof map](../../lean/docs/hasse-jump.md#tranche-46-drafts), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-46-replay) and [verification record](../../VERIFY-196.md#tranche-46).

## Tranche 47 drafts

For the four-element diamond, the bottom and top can share a colour in the undirected expression. They have exactly the same neighbours. The [orientation pass](../../lean/MathProofs/HasseJump/OrientTape.lean) checks which vertex sends a cover outside its child. This separates the bottom from the top before the directed joins. The order matrix supplies the directions, and a stack stores only the vertex names and current base colours.

With a supplied undirected $k$-expression for the cover graph, the [cost draft](../../lean/MathProofs/HasseJump/OrientQueryTime.lean) charges $g(4k)$ for the jump number and size histogram, and $g(4k+2)$ for a conditioned histogram, ranking, unranking or an optimal list. Time and output size are polynomial in the coded input size plus that allowance. The two temporary colours enter after orientation. Finding an expression and charging conversion from a general DAG remain open.

The [list at index zero](../../lean/MathProofs/HasseJump/OrientQueries.lean) is always optimal. At any valid index the [actual bumps determine the index](../../lean/MathProofs/HasseJump/OrientRepresentatives.lean). Changing the expression or adding high zero bits preserves the returned list for the same numbered order. A five-element antichain has just one indexed bump set and 120 optimal extensions. See the [proof map](../../lean/docs/hasse-jump.md#tranche-47-drafts), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-47-replays) and [verification record](../../VERIFY-196.md#tranche-47).

## Tranche 48 drafts

Suppose a directed expression first combines vertices $0$ and $2$, then adds $1$ and inserts $0\to1\to2$. At the first union the two endpoints are comparable in the final order even though the path leaves the cut. Inserting a direct arc $0\to2$ later, even twice, changes neither that comparison nor the two covers.

The [first scan](../../lean/MathProofs/HasseJump/DagOrder.lean) computes strict reachability from a supplied named $k$-expression. The [second scan](../../lean/MathProofs/HasseJump/DagTape.lean) uses the full matrix to recover the profiles at each cut. With $p=3k4^k$, an input of $L$ instructions yields at most $L(1+\min\{n,p\})^2$ instructions. The [conversion bound](../../lean/MathProofs/HasseJump/DagTime.lean) is polynomial in the coded input size plus $4^k$, including the cost of computing the power.

For a request of size $s$, the [query bounds](../../lean/MathProofs/HasseJump/DagQueryTime.lean) are polynomial in $s+g(p)$ for the histogram and jump number, and in $s+g(p+2)$ for the conditioned histogram, the binary walks and optimal lists. The [invariance result](../../lean/MathProofs/HasseJump/DagInvariance.lean) allows different tapes and palettes if reachability on the numbered vertices agrees. A valid optimal index selects one list per maximum bump set. Multiple extensions can have that same set.

The caller supplies a valid expression listing every vertex. A diagonal test checks acyclicity under these hypotheses. Finding or parsing an expression is outside the result. See the [proof map](../../lean/docs/hasse-jump.md#tranche-48-drafts), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-48-replay) and [verification record](../../VERIFY-196.md#tranche-48).

## Tranche 49 drafts

With no rows, the empty family admits an empty hitting word. A family containing an empty set does not. Both inputs give the same two-vertex order, the same eight instructions and jump number zero. This is why the [reduction](../../lean/MathProofs/HasseJump/ThinMachine.lean) keeps the original table and its two dimensions while calling the solver.

With $q$ rows and $m$ sets, one [linear expression](../../lean/MathProofs/HasseJump/ThinQuery.lean) on $8q+7$ colours describes both the directed covers and the undirected Hasse graph. Its $L$ instructions and $N$ vertices satisfy $N+L+1\le 98(q+m+1)^8$. In the directed case the [tape and its dimensions](../../lean/MathProofs/HasseJump/ThinDirected.lean) also determine the order matrix.

The [value test](../../lean/MathProofs/HasseJump/ThinProjection.lean) compares the jump number with a target computed from the table. Given any optimal list, the [word decoder](../../lean/MathProofs/HasseJump/ThinWord.lean) reads the surviving witness pairs and checks the resulting word against every set. Both procedures use one call and polynomial overhead. A $2^{o(k\log k)}$ factor times a polynomial in the input size would therefore give a $2^{o(q\log q)}$ factor for the source problem. The [conditional result](../../lean/MathProofs/HasseJump/ThinTime.lean) takes source hardness as a premise. Deriving it from ETH in the formal model remains open.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-49-drafts), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-49-replay) and [verification record](../../VERIFY-196.md#tranche-49).

## Tranche 50 drafts

The [decomposition procedure](../../lean/MathProofs/HasseJump/BagOutput.lean) reports the first accepted guess $t$, the measured width $b$ and a tree of bags. For Hasse treewidth $w$ the draft gives $t\le w\le b\le5(t+1)$. On a seven-element chain the replay gives $(t,w,b)=(0,1,4)$. The [tree code](../../lean/MathProofs/HasseJump/BagOutputSize.lean) uses at most $2n+1$ records and fits the proposed [search time](../../lean/MathProofs/HasseJump/BagOutputCost.lean). Exact width computation within that bound remains open.

The [joint lower bound](../../lean/MathProofs/HasseJump/ThinWidthTime.lean) assumes hardness of thin Hitting Set in the same cost model. This one assumption gives the [feedback number premise](../../lean/MathProofs/HasseJump/ThinFeedback.lean) and exclusions for both jump outputs under treewidth, pathwidth and the supplied linear expression bounds. The jump solver may even receive a [list of path bags](../../lean/MathProofs/HasseJump/ThinPathBags.lean). Its parameter can be the width measured on the list, with a polynomial factor in the entire input code. The passage from ETH to the common premise remains open.

These are unverified drafts. See the [proof map](../../lean/docs/hasse-jump.md#tranche-50-drafts), [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-50-replays) and [audit handoff](../../VERIFY-196.md#tranche-50-checks).

## Tranche 51 drafts

A diamond and its lift each need one vertex deleted to break every cycle. Identify the top of one diamond with the bottom of another. The shared vertex breaks both cycles, but its two copies lie on different cycles in the lift. This example needs two deletions there. The [general bound](../../lean/MathProofs/HasseJump/PairFeedback.lean) puts the minimum for the lift between the original minimum and twice that minimum.

For a supplied deletion set of size $K$ leaving stars, the lift has treedepth at most $2K+4$ and treewidth and pathwidth at most $2K+3$. When the spokes at each centre all point the same way, [one centre copy](../../lean/MathProofs/HasseJump/StarRadius.lean) lies within two steps of every surviving copy in that component. Its diameter is at most four.

The [query builder](../../lean/MathProofs/HasseJump/AnchorCost.lean) takes the anchor count $K$, padding parameter $p$, shift $T$ and a list of triples $(s,t,d)$ in unary. It creates the dummy and private predecessors, computes reachability and covers and returns a height-two order, the doubled anchor list and the exact jump number. Its [count](../../lean/MathProofs/HasseJump/AnchorCount.lean) is the number of order-preserving bijections for the original generators. The separate graph reduction, identification with the labels of [PR #194](https://github.com/derekblair/math-proofs/pull/194) and arithmetic costs remain open here.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-51-drafts), [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-51-replays) and [verification record](../../VERIFY-196.md#tranche-51).

## Tranche 52 drafts

With one anchor and two identical unit items going to the sink, the two roots can appear in either order. At shift one, primes five and seven give 12 and 240 extensions. The [label bijection](../../lean/MathProofs/HasseJump/AnchorLabels.lean) keeps these two choices distinct. [Transporting the generators](../../lean/MathProofs/HasseJump/AnchorGenerator.lean) preserves the count under every enumeration of the items, even when some padding is truncated.

Starting with the unary number of calls $k$, positive threshold $D$, anchor count $K$, shift and item list, the [batch procedure](../../lean/MathProofs/HasseJump/AnchorBatch.lean) scans for the first $k$ primes above $D$. Bertrand's postulate [guarantees enough entries](../../lean/MathProofs/HasseJump/AnchorPrimes.lean) through $2^kD$. Emitting all queries takes time polynomial in the input size plus $2^k$. Computing [the replies](../../lean/MathProofs/HasseJump/AnchorReplies.lean) is FPT in $k+K$ assuming an FPT counter for the diameter-four promise.

The [joint draft](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarBatch.lean) uses the definitions and theorems of [PR #194 at its pinned commit](https://github.com/derekblair/math-proofs/tree/69bc78a14908875dd53dc451f8cad5d2f47aa4e8/lean/MathProofs/HasseStarForest). For a simple graph on $n$ vertices and $k\ge2$, set $S=2(k+1)(n+1)^2$. The $k$ actual calls have fewer than $2^{k+1}S^{59}$ vertices each. The deletion list has $2(k^2+1)$ entries. Chinese remainder reconstruction gives $k!$ times the number of $k$-cliques. The draft `recover_answers` divides by this multiplicity.

The joint check needs both libraries. Tranche 52 left the machine costs of building the input and of decoding, reconstruction and exact division open. See the [proof map](../../lean/docs/hasse-jump.md#tranche-52-drafts), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-52-replays) and [verification handoff](../../VERIFY-196.md#tranche-52).

## Tranche 53 drafts

For $k\ge2$ the [matrix algorithm](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarEmit.lean) numbers the vertices from zero, lists the increasing colour pairs and emits the six types of item in a fixed order. The [cost proof](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCost.lean) starts at the matrix. Each of the $k$ queries supplies the optimum and $2(k^2+1)$ deletions leaving components of diameter at most four. Every optimum bumps the known private pairs.

The [arithmetic proof](../../lean/MathProofs/HasseJump/AnchorArithmetic.lean) accounts for the bits in intermediate products, factorials, powers, remainders and quotients. Each exact answer is [reduced at once](../../lean/MathProofs/HasseJump/AnchorReports.lean). The list then stores just the prime, half the vertex count and the residue. One [Chinese remainder sum](../../lean/MathProofs/HasseJump/AnchorRemainders.lean) yields the ordered count on these inputs. Division by $k!$ gives the ordinary count. The algorithm returns one for $k=0$ and the vertex count for $k=1$.

The [joint implication](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarReduction.lean) assumes an FPT counter with the diameter-four promise. The resulting clique counter has parameter $k$ alone. [Testing positivity](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarDecision.lean) gives the W[1] decision consequence for both diameter four and diameter five. Formal #W[1] completeness of the counting source is outside this result. The two audits and the render remain pending. See the [proof map](../../lean/docs/hasse-jump.md#tranche-53-drafts), [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-53-replays) and [handoff](../../VERIFY-196.md#tranche-53).

## Tranche 54 drafts

The [prime window](../../lean/MathProofs/HasseJump/AnchorWindow.lean) ends at $(32(D+24k+1))^4$. For $D>0$ the first $k$ tags agree with the doubling scan, in order. At $D=0$ the [emitter](../../lean/MathProofs/HasseJump/AnchorWindowCost.lean) preserves the dummy tags. The new implementation has polynomial time and total output size in the unary batch input. With an FPT exact counter, the [batch of answers](../../lean/MathProofs/HasseJump/AnchorReplies.lean) and [final quotient](../../lean/MathProofs/HasseJump/AnchorRecovery.lean) are FPT in the anchor count $K$ alone.

Starting from a graph with $n$ vertices and unary $k$, the [exact reduction](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTranscript.lean) charges preparation, the total question size and recovery on genuine replies. Their sum is polynomial in $n+k+1$, independently of the cost of obtaining the answers. For $k<2$ this procedure asks nothing.

For $k\ge2$, [decision](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTruthTable.lean) uses just one bit for each of the same $k$ queries. Does its prime divide the number of optimal extensions? By the [residue identity](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarDivisor.lean) this is equivalent to divisibility of the ordered clique count. The primes are distinct and their product exceeds $n^k$, so a clique exists exactly when some answer is negative. Each question supplies the optimum and $2(k^2+1)$ deletions leaving a forest with component diameters at most four. The prime is part of the input and may vary. No fixed-modulus claim follows.

**PARTIAL and UNVERIFIED.** The graph proofs use the separate joint check with PR #194. See the [proof map](../../lean/docs/hasse-jump.md#tranche-54-drafts), [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-54-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-54-checks).

## Tranche 55 drafts

One variable, weight one and no clauses give a unique assignment. In the wide decision graph, the slot has four ways to fill its unused endpoint digits and each of the two gaps has two ways to fill its unused value. Those choices give sixteen cliques. The [new graph](../../lean/MathProofs/HasseJump/ClauseGraph.lean) isolates every certificate that leaves a nonzero unused digit. All remaining coordinates of a full clique are forced by its increasing slots. The [bijection](../../lean/MathProofs/HasseJump/ClauseBijection.lean) includes weight zero, empty clauses and unused variables.

The [counting class](../../lean/MathProofs/HasseJump/CountingClass.lean) uses parsimonious FPT reductions to counting weight-$k$ assignments of signed CNF for some fixed clause width $d$. This follows the formula convention of [Flum and Grohe, Definition 13](https://people.csail.mit.edu/rrw/presentations/counting-k-paths.pdf#page=10) with the cost and bound conventions of PR #191. The [completeness draft](../../lean/MathProofs/HasseJump/ClauseReduction.lean) handles both directions for ordinary clique counting in each model.

The [joint proof](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) gives nonadaptive reductions from every member of that class. [From a formula](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarFormula.lean), there are exactly $r=k+1+(2k+1)^d$ questions, each with $2(r^2+1)$ deletions. Preparation, total question size and recovery on genuine replies are polynomial for fixed $d$. Only the implication that all members are FPT assumes an FPT counter. No target membership or separation result is claimed.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-55-drafts), [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-55-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-55-checks).

## Tranche 56 drafts

Take two clauses that require opposite values of the same variable. If two rows of a thin Hitting Set instance can both choose its column, each clause can see a different assignment. The [new queries](../../lean/MathProofs/HasseJump/ThinPalette.lean) require every column to occur. The hitting word then permutes a list of values, and the reduction can enumerate just the possible multisets. Three [synchronized copies](../../lean/MathProofs/HasseJump/ThinCopies.lean) of each block let a clause use variables from the same block in all three positions.

The [hypothesis](../../lean/MathProofs/HasseJump/ThinBooleanETH.lean) rules out a $2^{o(n)}(n+m+1)^{O(1)}$ decision procedure for Boolean 3-SAT on $n$ variables and $m$ legal clauses in the chosen cost model. No sparsity or occurrence bound is imposed. The proposed consequence rules out $2^{o(k\log k)}$ times a polynomial for computing the jump number or finding an optimal list at height at most two. It includes Hasse treewidth, pathwidth, a supplied path decomposition and supplied directed or undirected linear expressions. The feedback vertex number bound concerns the underlying graph's treewidth and pathwidth.

**PARTIAL and UNVERIFIED.** These are conditional optimization lower bounds. The [proof map](../../lean/docs/hasse-jump.md#tranche-56-drafts) lists the proposed statements and costs. The [finite replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-56-replays) tests the reduction to thin sets. The [bakkie handoff](../../VERIFY-196.md#tranche-56-checks) covers the remaining Lean checks and PDF render.

## Tranche 57 drafts

The chain $a<b<c$ can be presented with the extra arc $ac$. Selecting $ab$ and $bc$ gives a valid consecutive block. After reversing the selected pairs one can get from $c$ back to $a$. A test that rejects every unused arc with a return path would therefore reject a valid selection. The [closed-set test](../../lean/MathProofs/HasseJump/AnnotationCuts.lean) checks only unused covers for such a path, after testing the original graph for cycles.

The [finite verifier](../../lean/MathProofs/HasseJump/AnnotationScript.lean) processes one annotated expression. It tests whether the requested matrix entries have actual endpoints, clears the consumed slots and checks the remaining capacity. The [proposed final equivalence](../../lean/MathProofs/HasseJump/AnnotationRealized.lean) allows additional bumps. Acceptance requires all local checks, closed slots at the root and a single linear extension realizing every selection.

**PARTIAL and UNVERIFIED.** The draft uses classical predicates. Generating executable tables, relating accepted scripts bijectively to the earlier named annotation words and charging a counter in that order remain open. See the [proof map](../../lean/docs/hasse-jump.md#tranche-57-drafts), [finite tests](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-57-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-57-checks).

## Tranche 58 drafts

If two differently named leaves have the same label before a union, either might supply the tail of a selected arc into the other child. The verifier can give both choices the same report. The [new table](../../lean/MathProofs/HasseJump/AnnotationTable.lean) adds their multiplicities. A prefix fixing the flags of one leaf may distinguish these choices.

The [proposed bijection](../../lean/MathProofs/HasseJump/AnnotationWords.lean) uses the original postorder questions on a supplied directed expression, including a DAG with shortcuts. Every label must occur in the palette list. Repeated occurrences read the same cell. Each accepted word identifies a feasible required subset, and its true outgoing leaf flags count the selected pairs. The [binary walks](../../lean/MathProofs/HasseJump/AnnotationIndex.lean) rank and recover these words at any specified size. The largest nonempty size is the maximum bump count.

**PARTIAL and UNVERIFIED.** These are classical finite tables. The transition implementation and machine running time for this order remain open. The [proof map](../../lean/docs/hasse-jump.md#tranche-58-drafts) and [finite tests](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-58-replays) describe the scope. The updated source needs a [coordinator build and render](../../VERIFY-196.md#tranche-58-checks).

## Tranche 59 drafts

One occupied colour can stand for several vertices. When two leaves acquire the same colour $i$, the [finite record](../../lean/MathProofs/HasseJump/AnnotationRaw.lean) keeps $(i,i)$ as evidence of two distinct vertices. The same operation works after marking subsets with Boolean flags. A [single-input test](../../lean/MathProofs/HasseJump/AnnotationSparseRun.lean) asks whether a common permutation realizes an annotation.

For a supplied directed term presenting a DAG, the [grouped table](../../lean/MathProofs/HasseJump/AnnotationSparseTable.lean) gives a [histogram](../../lean/MathProofs/HasseJump/AnnotationSparseHistogram.lean) for any prefix. Every numerical column counts distinct feasible selections of that size. The highest nonempty column at the empty prefix gives the maximum number of bumps. Ranking and recovery use the same counts in postorder. Equal labels may merge choices, so each retained key carries its full multiplicity.

**PARTIAL and UNVERIFIED.** The [bound](../../lean/MathProofs/HasseJump/AnnotationSparseTrials.lean) counts candidates for report transitions. A machine cost proof for this implementation is open. Consult the [proof map](../../lean/docs/hasse-jump.md#tranche-59-drafts), [finite examples](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-59-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-59-checks).

## Tranche 60 drafts

The three widths in the seven-vertex chain example play different roles. The separator search first succeeds at zero. The Hasse path has treewidth one. The returned bags have measured width four. The [new check](../../lean/MathProofs/HasseJump/BagReportCheck.lean) verifies the first success and the supplied bags separately. If the two reported endpoints agree, their common value gives exact treewidth. In general they give an interval.

The [paired output](../../lean/MathProofs/HasseJump/SolutionCheck.lean) also includes a numerical list and its jump count. On an arbitrary received list, the [polynomial check](../../lean/MathProofs/HasseJump/WitnessRowsCost.lean) tests order, coverage, distinctness and the count. To check optimality, [compare the count](../../lean/MathProofs/HasseJump/SolutionReview.lean) with the solver’s value. Any tied optimum passes. Production of the pair [charges both searches](../../lean/MathProofs/HasseJump/SolutionCost.lean). At tranche 60 the cost of checking arbitrary bags and of determining exact treewidth within the proposed time remained open.

**PARTIAL and UNVERIFIED.** See the [proof map](../../lean/docs/hasse-jump.md#tranche-60-drafts), [finite tests](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-60-replays) and [coordinator handoff](../../VERIFY-196.md#tranche-60-checks). The [focused solver audit](../../lean/HasseJumpSolutionAudit.lean) and [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) each inspect their own project imports. The full library audit is also pending.

## Tranche 61 drafts

On the seven-vertex chain the first successful guess is zero. The solver returns width four, but [all five widths from one through five](../../lean/MathProofs/HasseJump/BagWidths.lean) are possible in a passing report. A single bag containing the whole chain is a valid decomposition of width six. The report limit rules it out.

The [stack check](../../lean/MathProofs/HasseJump/BagScan.lean) reads a tape once per vertex, keeping three bits per pending subtree. A separate pass checks the tree shape even on the empty order. Testing the bags and their measured width has [polynomial cost](../../lean/MathProofs/HasseJump/BagInspectCost.lean) in the code size. Checking a full message also requires the first successful guess. One [reference computation](../../lean/MathProofs/HasseJump/SolutionVerdictCost.lean) suffices to return both acceptance and acceptance with an optimal list. Its proposed time is $C((w+2)^{73(w+1)}(s+1))^E$ at actual Hasse treewidth $w$, with the order and the whole message included in $s$.

A [short tape](../../lean/MathProofs/HasseJump/BagShort.lean) with exactly $2n+1$ records can witness any true upper bound on treewidth. The [two minima](../../lean/MathProofs/HasseJump/SolutionLeast.lean) can occur in one passing message. The proof starts with a width witness. Finding one at minimum width within the proposed time remains open.

**PARTIAL and UNVERIFIED.** See the [proof map](../../lean/docs/hasse-jump.md#tranche-61-drafts), [finite tests](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-61-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-61-checks). The [TeX](paper.tex) includes the new section. The [PDF](paper.pdf) remains at tranche 42 pending coordinator regeneration.

## Tranche 62 drafts

The [new reduction](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarResidueCost.lean) asks for the jump count modulo the prime included in each question. The caller keeps the prime and order, so the [reader](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarResidues.lean) can reconstruct the old arithmetic report from that one number. Even with the questions attached, all the replies together use [at most twice the question-list size](../../lean/MathProofs/HasseJump/CountingResidues.lean). For the promised orders with supplied deletions to diameter-four forests the draft recovers the exact source count for every member of the counting class. It uses varying primes. A divisibility bit suffices for the earlier decision reduction.

For the directed expression route, take the rows that occur with no prefix restriction. [One program](../../lean/MathProofs/HasseJump/AnnotationProgram.lean) assigns each such row an address. Rejecting a local choice sets its contribution to zero and preserves that address. This gives [all requested sizes from one evaluation](../../lean/MathProofs/HasseJump/AnnotationQueries.lean) and lets the same program serve every step of ranking and recovery. The indices refer to feasible required sets in annotation order. The [time bound](../../lean/MathProofs/HasseJump/AnnotationPreparedTime.lean) starts with the numerical program supplied. The cost of generating it remains open.

**PARTIAL and UNVERIFIED.** The [TeX](paper.tex) adds `sec:prime-residues` and `sec:annotation-program`. See the [proof map](../../lean/docs/hasse-jump.md#tranche-62-drafts), [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-62-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-62-checks). The joint proof needs the pinned PR #194 objects. The PDF remains at tranche 42 pending coordinator regeneration.

## Tranche 63 drafts

On a three-vertex chain, removing the middle vertex from the Hasse graph leaves two isolated vertices. Recomputing covers on the remaining order would give an edge. The [region test](../../lean/MathProofs/HasseJump/BagRegion.lean) uses the original edges. At each vertex the [table](../../lean/MathProofs/HasseJump/BagTable.lean) distinguishes interior, root and absent. One passing tape per key suffices because the [replacement argument](../../lean/MathProofs/HasseJump/BagTableProof.lean) uses only its region, prescribed root, length and width allowance.

The [exact search](../../lean/MathProofs/HasseJump/BagMinimum.lean) returns the least width and a tape of $2n+1$ records. Its proposed cost is polynomial in $3^n+n$. To keep the original time bound for the joint report, the [adaptive search](../../lean/MathProofs/HasseJump/BagCutoff.lean) tests a budget computed from the first successful guess. At guess zero it accepts $n=39$ and rejects $n=40$. Even an accepted table can be too large for practical use. On rejection the solver keeps the original decomposition. The list and guess stay fixed in both cases.

For actual Hasse treewidth $w$, the draft guarantees exact width within the proposed parameterized time when $3^n\le (w+2)^{2(w+1)}$. The general case remains open.

**PARTIAL and UNVERIFIED.** The [TeX](paper.tex) adds `sec:bag-table`, `thm:bag-table` and `cor:bag-cutoff`. See the [proof map](../../lean/docs/hasse-jump.md#tranche-63-drafts), [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-63-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-63-checks). The PDF remains at tranche 42 pending coordinator regeneration.

## Tranche 64 drafts

The three-element chain needs two colours and six instructions for its undirected cover graph. The endpoints can share a colour. In the directed graph the two arcs have different heads and different tails. A single link on two colours cannot complete that path. The directed minimum is three colours and seven instructions.

The [search](../../lean/MathProofs/HasseJump/ExpressionSearch.lean) records the partial colouring and the pairs of colours that later joins will connect. Two subterms can disagree about an arc that a future join supplies. For each such key the table keeps a shortest witness, breaking ties by candidate order. The [two minima](../../lean/MathProofs/HasseJump/ExpressionHasse.lean) satisfy $k_U\le k_D\le4k_U$. The empty constructor also needs a colour.

The [machine bound](../../lean/MathProofs/HasseJump/ExpressionSynthesisTime.lean) for either search is polynomial in $(k+1)^n2^{k^2}+n$ at its own minimum $k$. With $k=k_U$, the [same bound](../../lean/MathProofs/HasseJump/ExpressionFromOrder.lean) covers the histogram, jump number and a first optimal list. Add the request size for conditioned counts, ranking, unranking and indexed list output. Indices distinguish feasible sets of required arcs. Several extensions may realize one such set. The exponential factor in $n$ leaves the fixed-parameter expression search problem open in the formalization.

**PARTIAL and UNVERIFIED.** The [TeX](paper.tex) adds `sec:expression-search`, `thm:expression-search` and `cor:expression-queries`. See the [proof map](../../lean/docs/hasse-jump.md#tranche-64-drafts), [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-64-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-64-checks). The PDF remains at tranche 42 pending coordinator regeneration.

## Tranche 65 drafts

**PARTIAL and UNVERIFIED.** The [TeX](paper.tex) adds `sec:power-cutoff` and `sec:weighted-ports`. See the [proof map](../../lean/docs/hasse-jump.md#tranche-65-drafts), [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-65-replays) and [verification plan](../../VERIFY-196.md#tranche-65-checks). The PDF still covers tranche 42.

**Exact search.** The fixed exponent is chosen once for the algorithm. A family of orders always takes the exact branch for some such choice precisely when there is a constant $c$ with $3^n\le(w+2)^{c(w+1)}$ throughout the family. Here $w$ is Hasse treewidth. At degree one every order with at most 39 vertices qualifies, including width zero. The test uses the first successful guess. A rejected input still gets the original valid decomposition, which may itself have minimum width.

**Weighted search.** A colour can contain two vertices that have identical outside neighbours and different edge weights to them. Store the name of the exposed vertex in each direction. Charge a selected pair at the fork that first brings its endpoints together. Keeping the maximum per report and register assignment suffices for the optimum. With the listing fixed, the same pair bits break ties across presentations. For signed inputs the output is an optimal required subset. A realizing list can have additional negative bumps.

**Limits.** The weighted bound counts candidates. It leaves arithmetic, record operations and pruning time uncharged. Even an edgeless term with $m$ vertices in each of $k$ colours can produce at least $(m+1)^{2k}$ stored rows before the root test. Only the empty selection passes there. This lower bound is specific to the table. The all-input exact-width problem within the stated time and fixed-parameter expression algorithms for general weights remain open.

## Tranche 66 draft

**PARTIAL and UNVERIFIED.** The [TeX](paper.tex) adds `sec:weighted-index` and `thm:weighted-index`. The PDF remains at tranche 42 pending the coordinator’s render. See the [proof map](../../lean/docs/hasse-jump.md#tranche-66-drafts), [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-66-replay) and [verification plan](../../VERIFY-196.md#tranche-66-checks).

On a two-element chain with cover weight $-1$, clipping makes both the empty set and the single edge optimal. Trimming after counting would count the empty set twice. The new table rejects negative edges as soon as their endpoints meet. It counts all ties for the original maximum, including alternatives using zero-weight edges.

Each index identifies one maximum-weight **required subset** in the annotation order of a supplied expression. The program returns its matrix and one list realizing it. The list may have extra negative bumps. Ranking reads the selected matrix. The count at the empty prefix is independent of the presentation, while the ordering of indices can change.

For each fixed palette the proposed numerical query bound is polynomial. The exponent may grow with the palette size. The proof assumes the packet and the relevant auxiliary lists have been prepared. The machine time for generating them from the expression and binary weights remains open.

## Tranche 67 draft

**PARTIAL and UNVERIFIED.** The [TeX](paper.tex) includes four new statements. The [proof map](../../lean/docs/hasse-jump.md#tranche-67-drafts) links each to its source. The [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-67-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-67-checks) record the evidence and remaining work.

| Paper label | Scope |
|---|---|
| `thm:bank-time` | A fixed power activates exact search on a family exactly when a tree program can write the full ternary table in time polynomial in $(w+2)^{w+1}+n$ on that family. A single witness may cost less. |
| `thm:binary-replies` | For exact counts supplied as binary digits, the caller pays for the whole tagged transcript and its decoding. Oracle evaluation is separate. |
| `thm:matrix-routes` | The named expression generates both auxiliary lists. On a supplied cardinality packet, a single polynomial degree covers all palettes. A palette-dependent factor remains. The largest size yields a minimum-jump list with exactly the selected bumps. |
| `thm:directory-time` | Even at zero weights the full signed directory can be too long for fixed-parameter emission on the tree machine. This result leaves other representations open. |

The numerical packet is still supplied for the matrix queries. The signed bound is polynomial for each fixed palette. Generation in that time and an FPT algorithm for arbitrary weights remain open. The coordinator still needs to render and inspect all changes since tranche 42.

## Tranche 68 draft

**PARTIAL and UNVERIFIED.** The [proof map](../../lean/docs/hasse-jump.md#tranche-68-drafts) links the three new statements in the [TeX](paper.tex) to the Lean sources. The [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-68-replays) give finite checks. The [handoff](../../VERIFY-196.md#tranche-68-checks) lists the pending Lean checks and paper render.

| Paper label | Scope |
|---|---|
| `thm:bank-slices` | On the tree machine, writing every cell of the ternary table is FPT on a family exactly when the number of vertices is bounded at each Hasse treewidth. Antichains already violate this condition. Computing only the width or a single optimal tape remains a separate problem. |
| `thm:binary-run` | The list of tagged answers, including the saved questions, costs at most twice the question list in code size. If a binary counter runs in FPT time on the diameter-four instances, then so do transcript generation and source counting. |
| `thm:dense-tape` | For each fixed positive palette a polynomial-time machine computes prefix histograms and indexes selections from the named tape, vertex count and colour list. Given an optimum index it constructs the order, checks acyclicity and range, and returns the jump number, bump matrix and a minimum-jump list. |

The last construction assumes valid syntax, full vertex coverage and a list covering the palette. It indexes distinct feasible required subsets in expression order. Several optimal extensions can share one index. It avoids preparing the numerical packet for cardinality queries. The finite tables and polynomial may depend on the palette. A uniform FPT bound for this construction and the corresponding result for arbitrary signed weights remain open.

## Tranche 69 draft

**PARTIAL and UNVERIFIED.** The three new subsections appear in the [TeX](paper.tex). The coordinator still needs to check the Lean sources on bakkie and regenerate the PDF. See the [proof map](../../lean/docs/hasse-jump.md#tranche-69-drafts) and [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-69-replays).

| Paper label | Scope of the draft |
|---|---|
| `thm:active-width` | With $m$ vertices incident to Hasse edges, search uses $3^m$ cells and restores every isolated vertex with two records. The modified automatic solver keeps the previous jump and width guarantees. Antichains now require one cell. Matchings still force exponential output for this table at width at most one. |
| `thm:word-output` | At the diameter-four target and at each source in the bounded clause width counting class, exact natural and canonical binary output have equivalent FPT costs. Given an FPT target counter, one run returns both the tagged replies and the source digits. |
| `thm:palette-reader` | A numerical interpreter reads finite tables depending only on the palette. With the tables supplied or hardwired, each query has a common polynomial degree across palette sizes. A single machine producing correct tables from the palette size would give uniform FPT time. |

The matching obstruction applies to writing an entire table. Finding a single minimum-width decomposition within the automatic solver’s bound on every order remains open. Existence of an efficient counter is a hypothesis for the combined run. The palette construction gives a Lean function for the tables. The next tranche takes up the machine run for this generator. Optimum indices distinguish bump sets, and multiple optimal extensions can share a bump set.

## Tranche 70 draft

**PARTIAL and UNVERIFIED.** The [current TeX](paper.tex) contains three additions. The [proof map](../../lean/docs/hasse-jump.md#tranche-70-drafts) links their statements to the Lean files. See the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-70-replays) and [coordinator handoff](../../VERIFY-196.md#tranche-70-checks). The PDF still covers tranche 42.

**Exact width on disconnected inputs.** In `thm:component-width`, let $b$ be the largest Hasse component size. The search uses time polynomial in $3^b+n$ and returns $2n+1$ records at minimum width. The automatic solver in `cor:component-guard` pays for both branches, keeps every earlier exact answer exact and always attains minimum width on matchings. A connected chain still requires exponentially many entries in this table. The all-input exact width bound remains open.

**One binary digit per question.** In `thm:count-position`, the FPT costs of computing an exact count and deciding any one binary digit imply each other for both the target and the source class. For original batch code size $Q$, at most $Q$ positions are queried and their tagged replies cost at most $4Q$. The expanded questions can take quadratic space. The oracle calls are fixed in advance and can depend in number on input size. Running the full reduction in FPT time assumes an FPT solver for the target decision problem.

**One generator for every palette.** The draft of `thm:palette-machine` supplies the machine run required by tranche 69. It includes generation of all palette data in the proposed uniform FPT bound for cardinality queries on a supplied named expression. The directory grows by repeated power sets. The result concerns feasible selections and their indices. Counting all linear extensions realizing an optimum selection is a different problem. Efficient generation of the shared expression packet, FPT expression finding and arbitrary signed weights remain separate questions.

## Tranche 71 draft

**PARTIAL and UNVERIFIED.** The [proof map](../../lean/docs/hasse-jump.md#tranche-71-drafts) gives the Lean entry points. The [numerical replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-71-replays) check finite cases. See the [bakkie handoff](../../VERIFY-196.md#tranche-71-checks) for pending checks and rendering.

| Paper label | Scope |
|---|---|
| `thm:boundary-width` | For cutoff $L$ the search returns $\min(w,L+1)$ and, when $w\le L$, an exact tape of $2n+1$ records. Choosing $L$ from the automatic guess gives an exact algorithm with a width-dependent exponent. Within the earlier time bound one machine for each fixed $K,d$ attains exact width when $w\le K$ or $n+1\le(w+6)^d$, and retains all earlier exact cases. |
| `thm:boundary-writer` | On the tree machine, writing this whole table in time polynomial in $(w+2)^{w+1}+n$ on a family is equivalent to $w\le K$ or $n+1\le(w+2)^d$ throughout the family for some fixed $K,d$. This restricts the output format. Exact width alone within this time on all orders remains open. |
| `thm:count-mail` | The caller generates every address and can read any Boolean rows within a bound independent of their lengths. It recovers the correct word on genuine answers. A full FPT execution assumes an FPT solver for individual target digits. |
| `thm:gate-packet` | One compilation of the supplied named expression serves lists of cardinality, ranking, unranking and checked optimum queries. Each list uses one operation. Uniform FPT time includes the palette directory, gates, path matrix and address lists. |

This program specializes a dense grid. Efficient production of the older sparse layout and of the signed packet, FPT expression finding and arbitrary signed weights remain open here. Indices distinguish feasible selections, which can have multiple realizing extensions.

## Tranche 72 draft

**PARTIAL and UNVERIFIED.** The [proof map](../../lean/docs/hasse-jump.md#tranche-72-drafts) lists the Lean modules. See the [finite controls](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-72-replays) and [coordinator checks](../../VERIFY-196.md#tranche-72-checks). The new sections appear in the TeX only.

| Paper label | Scope |
|---|---|
| `thm:district-width` | Let $m$ be the largest Hasse component size. With fixed $K,d$, the automatic time bound now covers exact width when $w\le K$ or $m+1\le(w+6)^d$, while retaining the earlier exact cases. The unconditional search has a width-dependent polynomial degree. |
| `thm:district-writer` | For the whole final list with repetitions, the tree machine has an FPT writer on a family exactly when $(m+1)^{w+1}\le f(w)(n+1)^e$ there. With the specified width factor, the criterion becomes a polynomial bound in $(w+2)^{w+1}+n$. This leaves open the cost of a single minimum-width tape on unrestricted inputs. |
| `thm:count-flat` and `cor:count-flat` | One nonadaptive list of digit questions has one Boolean reply list. Recovery costs depend only on the source even for malformed replies. Correctness needs genuine replies. Substitution by a decision truth table is characterized by the written size of the resulting list. Executing the reduction in FPT time still assumes an FPT target decider. |
| `lem:biclique-side` and `thm:biclique-batch` | For least undirected Hasse palette $k$ and largest balanced biclique side $s$, the draft combines the [Gurski–Wanke width bound](https://doi.org/10.1007/3-540-40064-8_19) with signed separator programs. The order, weights and a mixed batch suffice to obtain both a reusable packet and the answers in FPT time in $k\max(1,s)$. |

The signed indices distinguish optimal required subsets. A realizing linear extension can have extra negatively weighted bumps. In `cor:biclique-palette` one machine and one polynomial degree give a palette-only bound whenever the excluded balanced biclique size is a function of the palette. This is equivalent to a treewidth bound in terms of the palette on that family. General signed weights with the palette as sole parameter and FPT expression discovery remain open.

## Tranche 73 draft

**PARTIAL and UNVERIFIED.** See the [proof map](../../lean/docs/hasse-jump.md#tranche-73-drafts), [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-73-replays) and [verification handoff](../../VERIFY-196.md#tranche-73-checks).

| Paper label | Scope |
|---|---|
| `thm:pairs-width` and `thm:pairs-writer` | Write $q$ for the largest minimum vertex cover size of a Hasse component. Exact width search is FPT in $q$. For fixed $K,d$ the automatic time bound suffices when $w\le K$ or $q\le(w+6)^d$. The necessity result concerns writing the entire table with repeated rows. |
| `thm:count-calls`, `cor:count-depth` and `thm:count-normalize` | A list of calls composes through arbitrary decision truth tables when one charges for each occurrence. Writing the codes incurs a separate cost. On the tree machine a final size bound polynomial in code depth suffices. In every model the position target allows oversized indices to be clipped without changing any reply. |
| `lem:profile-classes` and `thm:profile-search` | Merge equal rows and columns of the strict order into $r$ classes. Either Hasse palette is unchanged. Restoring all $n$ names adds exactly $2(n-r)$ instructions to the shortest length. The machine searches on the smaller order and answers jump queries on the original one. |
| `lem:active-signed` and `thm:active-signed` | For $a$ endpoints of nonnegative covers, at most $a+a^2$ vertices suffice to preserve the optimum and every winning required subset. Time and written size for the reusable signed packet and a mixed batch are FPT in $a$. Zero weights count toward $a$. |

The signed prefix order uses only retained names. Ranking reads a full matrix. A successful index request returns a full matrix and a realizing extension, which can have extra negatively weighted bumps. The draft leaves open the general automatic bound for exact treewidth, minimum expression search and signed counting with the palette as sole parameter, and efficient generation of the earlier sparse and signed formats.

## Tranche 74 draft

**PARTIAL and UNVERIFIED.** The [proof map](../../lean/docs/hasse-jump.md#tranche-74-drafts) links the source modules. The [replay notes](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-74-replays) describe the finite checks. The [verification record](../../VERIFY-196.md#tranche-74-checks) gives the pending coordinator steps.

| TeX labels | Claim and scope |
|---|---|
| `sec:atom-width`, `lem:atom-contact`, `thm:atom-width`, `cor:atom-writer` | A connected set touching every exterior neighbour supplies a boundary vertex compatible with both a forest bag and every clique cut. The two boundary words may use different sets of letters. At true width $w$, let $a$ be the largest inseparable set left by the pair test. Exact search costs a polynomial in $(a+2)^{w+1}+n$. A guarded version retains the earlier automatic time bound. The converse bound for the tree machine counts all final cells, including repetitions. |
| `sec:count-distinct`, `lem:count-span`, `thm:count-distinct`, `cor:count-distinct` | With $2m$ vertices the sharp worst-case width is the bit length of $m!$. Even if a caller initially lacks a written bound, it can retain one original question for each numbered order and relevant position present. The joint reduction fills this interval exactly once per distinct numbered order. Running it through to a source answer still needs an FPT decider. |
| `sec:assembly-search`, `thm:assembly-search`, `thm:assembly-writer` | Search the profile quotient of each component separately. Reuse the largest local palette and translate names before taking disjoint unions. This gives a minimum palette and a bounded-length expression. Global shortest length is outside this construction. Three-colour chains already rule out writing the prescribed key lists in FPT time in the palette. |
| `sec:interval-signed`, `lem:interval-signed`, `thm:interval-signed`, `thm:interval-side` | Thin comparisons around endpoints of nonnegative covers. Keep all names, the full coordinate square and the original order for vertex recovery. Charge both separator searches through the earlier success. At fixed original palette, the smaller width is bounded exactly on families with bounded smaller biclique side. This gives a sufficient condition for signed queries. |

The unrestricted automatic bound for one minimum-width tape and the general palette-only bounds for expression search and signed batches remain open. The PDF predates all four sections.

## Tranche 75 draft

**PARTIAL and UNVERIFIED.** See the [proof map](../../lean/docs/hasse-jump.md#tranche-75-drafts), [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-75-replays) and [verification order](../../VERIFY-196.md#tranche-75-checks). The PDF predates these results.

| TeX labels | Draft result | Scope |
|---|---|---|
| `sec:scc-signed`, `lem:scc-signed`, `thm:scc-signed` | Add reverse steps for nonnegative covers and retain comparisons inside strong components. This preserves the winning matrices and their indices. Among monotone labellings tying every nonnegative cover, the computed partition simultaneously minimizes the smaller Hasse width and the smaller balanced biclique side before and after interval thinning. | Signed queries are FPT in the original least undirected palette plus the new side. The minima concern these structural bounds for the specified cuts. The decoder still needs the original order. |
| `sec:band-search`, `thm:band-search` | Keep the first name of each order profile. For $r$ representatives and largest cover distance $B$ after renumbering, write a common directed and undirected expression with $B+2$ colours and at most $2n+(B+1)r+1$ instructions. Its directed reading supports unweighted counts and indexing in FPT time in $B$. | The numbering matters. Chains in increasing order have $B\le1$. A permutation can make $B=n-1$ for the same chain. |
| `sec:two-search`, `lem:two-search`, `thm:two-search` | Two colours imply at most four order profiles per component. A polynomial budget test chooses between exact assembly and the sweep. In either mode the output decides every threshold through two and attains the minimum on success or when $B\le1$. | The test uses fixed constants $L\ge4$ and $e\ge0$. On failure the least palette is at least three and the sweep can use more than the minimum. |

The unrestricted palette-only bounds for signed batches and for discovering a least-palette expression remain open. This tranche leaves exact treewidth search and the joint counting reduction unchanged.

## Tranche 76 draft

**PARTIAL and UNVERIFIED.** The [proof map](../../lean/docs/hasse-jump.md#tranche-76-drafts) covers the grid construction, [Python replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-76-replays) and pending [coordinator checks](../../VERIFY-196.md#tranche-76-checks). The tracked PDF predates this section.

In `sec:grid-hardness`, the order depends only on the vertex count $n$ and the requested clique size $q$. The graph edges enter through the weight matrix. Write $m=q^2+2q$. The order has $2m(n+1)$ vertices, height at most two and both Hasse palettes at most $4m+1$.

* **Threshold.** In `thm:grid-hardness`, the first zero-one matrix permits score $m$ exactly for graphs with a $q$-clique. This works for feasible sets and for the total weight of actual bumps.
* **Known optimum.** With the second matrix the optimum is always $m$. The number of winning sets equals the number of $q$-cliques plus one when $q>0$. For $q=0$ the empty word occurs once. At full score no further pair can occur in a realizing extension, even at weight zero.
* **Consequence.** In `cor:grid-hardness`, an FPT algorithm in either least palette for the optimum or for a single validity flag in the signed batch would put every problem of W[1] in FPT. A whole count, followed by subtraction of the known offset, suffices for the bounded clause width counting class. The parsimonious statement concerns the suffix after the skip.

The inputs have independently specified weights. The count concerns distinct optimal required sets. Their realizing extensions can have multiplicities. General minimum-palette discovery, the earlier packet generation bounds and the Lean audits remain open.

## Tranche 77 draft

**PARTIAL and UNVERIFIED.** The [proof map](../../lean/docs/hasse-jump.md#tranche-77-drafts) lists the 30 new modules. See the [five finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-77-replays) and [verification record](../../VERIFY-196.md#tranche-77). The PDF predates these results.

* **Exact width.** For each set inseparable by clique deletions, cover every edge incident to that set. Let $h$ be the largest of the minimum cover sizes, allowing cover vertices outside the set. With $w$ the Hasse treewidth, the draft proves $w\le h$ and bounds the joint computation of an optimal extension and a minimum-width tape by $C((h+2)^{219(w+1)}(n+1))^E$. The order is the only input. The range of the guarded algorithm includes $h\le(w+6)^d$ at degree $d+1$.
* **Palette bounds.** Count the distinct pairs of incoming and outgoing neighbourhoods outside each part of a binary partition. Minimizing the maximum single count gives a lower bound. Minimizing the maximum sum at siblings gives the least palette for expressions using disjoint colours at each union, with a floor of one. The resulting interval brackets the unrestricted minimum within a factor of two. A second interval costs a polynomial in $2^R+n$ for $R$ the maximum number of order profiles in one component. It gives the exact answer through two colours. On the undirected pentagon it gives $[3,4]$ and the exact minimum is three.
* **Height at most two.** A link can be oriented by interchanging its operands. The palette, number of instructions and shortest lengths are preserved. Conditioning and indexing on a supplied undirected expression now use the directed compiler on the original palette with two extra colours. The two minimum palettes therefore agree on the weighted grid orders of tranche 76 as well.

The table output criteria apply to explicit lists. The width-only bound for one exact tape on every order and fixed-parameter discovery of an unrestricted minimum palette remain open here. The joint reduction with PR #194 still awaits verification.

## Tranche 78 draft

**PARTIAL and UNVERIFIED.** See the [proof map](../../lean/docs/hasse-jump.md#tranche-78-drafts), [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-78-replays) and [verification record](../../VERIFY-196.md#tranche-78). The tracked PDF predates these results.

* **Minimum palette from the order.** For a partial colouring, insert all links between distinct colours whose entire rectangle lies in the target graph. A valid term that any later colour joins could complete now realizes its induced graph. One retained term per partial colouring suffices. The time and written size are polynomial in $(k+1)^n+n$ for the respective least palette $k$. The returned tape uses at most $1+k^2$ times the shortest length at that palette. The earlier shortest-expression search still has its separate length guarantee.
* **Forest quotients.** Keep one representative for each pair of strict order rows and columns. If the undirected cover graph on representatives is a forest, reverse leaf deletion gives a common three-colour tape of at most $5n+1$ instructions. At each insertion only the parent leaf changes, and the new vertex retires before the next surrounding operation. The existing test through two colours then gives polynomial minimum-palette discovery in both readings.
* **Component cost.** For each index use $s_i=0$ when the fixed budget test passes or the quotient is a forest. Otherwise use the profile count $s_i=r_i$. The largest remaining table has $W=\max_i(k_i+1)^{s_i}$ rows, with empty maximum zero. Both the assembled expression and, in the undirected reading, the unweighted histogram, jump number and first optimal list cost a polynomial in $W+n$. Conditioning and indexing add the input request size to this argument. The compiler costs are included.
* **Limits.** On the tree machine the explicit colouring lists can be written in fixed-parameter time on a family exactly when $W\le g(k)(n+1)^e$ there. Chains meet this condition and fail the earlier full directory criterion. On the pentagon with a growing tail, the new lists still require at least $4^n$ rows despite a short three-colour tape. The new tape has $15+5t$ instructions on $t+5$ vertices. Both least palettes equal three. The lower bound applies to writing the lists. Discovery of one minimum-palette expression in fixed-parameter time remains open here.

The joint reduction with #194 awaits the [joint check](../../research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py). The width-only running time for returning one exact-width decomposition on every input and polynomial generation of the earlier signed and sparse packets at each fixed palette remain open.

## Tranche 79 draft

**PARTIAL and UNVERIFIED.** See the [proof map](../../lean/docs/hasse-jump.md#tranche-79-drafts), [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-79-replays) and [verification record](../../VERIFY-196.md#tranche-79).

* **Shortest expression.** In either reading let $k$ be the minimum palette and $V(a)=(a+1)^a2^{a^2}$. From the order alone the new search finds a shortest tape on $k$ colours in time and written size polynomial in $2^n+V(k)+n$. Each support costs one table slot per assignment of colours to exterior rows and future link matrix. A replacement can change which vertices share a colour. The proof uses a vertex with matching colour and exterior row in the original term to transport each endpoint of a cross edge.
* **Given supports.** A guide lists allowed vertex sets for every subterm. A polynomial test returns zero on failure and otherwise a value between the guided minimum $b$ and $2b$. On a feasible guide the exact solver costs a polynomial in $V(b)$ plus the joint input size, with a fixed degree. An infeasible guide can be rejected in polynomial time. An empty order needs a genuine empty instruction.
* **Discovery.** Reading the leaf names of a tape gives a permutation. Every subterm occupies one interval. Generating a permutation whose intervals admit $g(k)$ colours in fixed-parameter time is equivalent to generating a tape within that same palette bound. For bounded discovery with a variable bound it suffices to generate a permutation whose interval guide passes the numerical test with value bounded in $k$. This also suffices for the undirected unweighted jump report and an optimal extension.
* **Limits.** On the pentagon with a tail, input intervals suffice at palette three, bypassing the earlier explicit directory. On $m$ disjoint comparisons joining $i$ to $i+m$, input intervals cost exactly $m+1$ colours and the unrestricted minimum is two. A suitable permutation for arbitrary orders remains to be found. General fixed-parameter palette discovery and polynomial generation of the earlier sparse and signed packets at fixed palette remain open here.

The TeX adds `sec:exterior`, `sec:exterior-order` and `sec:exterior-span`. The factor $2^n$ still depends on the full order size. Tranche 78 retains its separate bound for finding the palette when the tape need not be shortest.

## Tranche 80 draft

**PARTIAL and UNVERIFIED.** The [TeX](paper.tex) adds `sec:probe`, `sec:probe-rank` and `sec:probe-time`. The [proof map](../../lean/docs/hasse-jump.md#tranche-80-drafts) separates the finite mathematics, the numerical reduction and the outstanding machine hypothesis. See the [six replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-80-replays) and [verification record](../../VERIFY-196.md#tranche-80). The PDF predates this work.

**Finding a permutation.** Let $k$ be the minimum positive undirected palette and $L=2^{3k+1}$. The written algorithm starts with the order alone and finds a permutation in time $L(n+1)^{O(1)}$. Its intervals support both readings, using at most $2L$ undirected and $4L$ directed colours. At each region keep at most $3k+1$ exterior vertices whose observations distinguish its exterior rows. Balance those vertices by a global cut. Even if the cut misses the region entirely it refreshes the tests with enough slack to peel one vertex. The search never needs $k$ as input.

**Terminal cuts.** Prescribe which tests must lie inside the cut, and minimize the binary rank across it. Each vertex supplies a unit vector and an adjacency row. A basis on the required vertices and independent representatives of free vertices certify the minimum. The search either adds one representative along a shortest path or finds the least minimizing side under inclusion. The draft gives two proofs of certificate existence, by deletion and by bounded search. The paper and [Python routine](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_terminal_cut_replay.py) implement the search argument with binary elimination.

**Remaining hypothesis.** In Lean it suffices to compute the minimum terminal rank as a single number in polynomial time. Excluding each vertex in turn recovers the least side. Further queries on height-two orders give the ranks of prefixes of columns and hence both sets of tests. The numerical stack charges even discarded trials and padded steps. Equivalently, test whether a prescribed split can be realized at a given rank budget. The number of rejected budgets below $n$ gives the minimum. This computation still needs a numerical implementation and cost proof. All new Lean results await verification.

This yields a written fixed-parameter algorithm for a bounded-palette tape, unweighted feasible-set counts by size, the jump number and one optimal extension. Multiplicities of extensions realizing a set are outside this count. The interval solver can still exceed the unrestricted minimum. Exact minimum-palette discovery in fixed-parameter time and polynomial generation of the earlier sparse and signed packets at each fixed palette remain open here.

## Tranche 81 draft

**PARTIAL and UNVERIFIED.** The [source](paper.tex) adds `sec:width-decisions` and `sec:pair-projection`. The [proof map](../../lean/docs/hasse-jump.md#tranche-81-drafts) records the repairs made after the failed coordinator build of `0606bd543931`. The [new checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-81-replays) are finite tests.

**One minimum-width tape.** On an $n$-vertex Hasse graph with $m$ edges and width $w$, handle $w\le1$ by the fixed cutoff. Otherwise use $w-1+\binom n2-m$ Boolean decisions on height-two orders of size $n+n^2$. All budgets lie between two and $w$, and all queried widths are at most $w+1$. A greedy completion makes the bags cliques. Component extraction still uses the original graph. This yields a tape of exactly $2n+1$ records and the original optimal jump witness. Agreement on the recorded calls suffices to reproduce the report. The Lean draft counts one trial per missing pair, and the polynomial overhead is a written argument. A decision procedure with the required width dependence, and machine costs for the reduction, remain open.

**Private pairs.** At height at most two the promise is equivalent to even size, all private comparisons and an acyclic cross graph. Strict closure on the owners gives an ordinary order of half the size with the same count, no larger Hasse treewidth and no larger feedback number. Map every deleted copy to its owner and retain each owner once. In a surviving forest of diameter at most four, the two forbidden five-edge paths force each projected component to be a uniformly oriented star. Conversely a cover lift doubles both the order size and the list length. This gives count-preserving maps both ways. The complexity implication in `JumpStarCounting` depends on the separate joint proof with PR #194.

The [PDF](paper.pdf) stays at tranche 42. After [verification](../../VERIFY-196.md#tranche-81-checks), the coordinator should rebuild from the current TeX on bakkie and inspect both new sections as well as the pending material since tranche 42.

## Tranche 82 draft

**PARTIAL and UNVERIFIED.** In `sec:probe-machine` the [TeX](paper.tex) supplies the scalar routine assumed by tranche 80. For a prescribed terminal split, start with a basis on the required vertices. At each reachable tag store one replacement family with its owner vacant. A successful search adds one independent vector. A closed search certifies that the current size minus the number of allowed vertices equals the minimum cut rank. After $n$ rounds the length gives the value, including at $n=0$. The table uses repeated binary span tests. Its cost proof gives a polynomial bound. The earlier quartic estimate applies to the separate implementation using coordinates.

For undirected minimum palette $k$ put $L=2^{3k+1}$. One permutation supports expressions on at most $2L$ undirected and $4L$ directed colours. The draft gives fixed-parameter discovery in each reading's own minimum and unweighted reports in the undirected minimum. These count feasible cover sets by cardinality. They also give the jump number and one minimizing list. Finding the unrestricted minimum palette in fixed-parameter time remains open.

**The limit of one order.** In `sec:probe-guides` take the comparisons $0<2$ and $1<3$. Every certified service leaves the names in increasing order. Its intervals need three colours, and two suffice without the restriction. Adding the leaf intervals of the earlier small-palette construction retains the general guarantee and attains the unrestricted optimum through two colours. The finite replay finds a remaining gap on the directed chain $0<2<4<3<1$.

In `sec:uniform-mail` only the ordinary order and its deletion list reach the extension counter. It counts on the whole order. Binary answers arrive in question order. The reader reconstructs tags from the source and handles repeated questions separately. At weight $k$ and fixed clause width $d$, the formula construction uses $r=k+1+(2k+1)^d$ queries with exactly $r^2+1$ deletions each. The joint proof depends on pinned PR #194.

See the [module map](../../lean/docs/hasse-jump.md#tranche-82-drafts), [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-82-replays) and [verification record](../../VERIFY-196.md#tranche-82-checks). The [PDF](paper.pdf) awaits the coordinator's [rebuild](#rebuilding-the-paper) and inspection of all changes since tranche 42.

## Tranche 83 draft

**PARTIAL and UNVERIFIED.** Three additions to the [TeX](paper.tex) separate the costs of finding witnesses from the cost of a single decision, a count or a list of subsets.

* **Width.** In `sec:width-machine` the decision machine receives a numbered order of height at most two and budget $j\ge2$. If its time is polynomial in the question size plus a nondecreasing $b(j)$, the coded reduction returns a minimum-width tape in time polynomial in $n+b(w)$. The joint output includes a minimum-jump extension. To obtain the desired joint time on arbitrary orders we still need the corresponding decision bound. The strict scan repeats successful calls, so its call count differs from the short transcript in tranche 81.
* **Counting.** In `sec:intrinsic-stars` ordinary extension counting takes only the poset. Its parameter $\delta$ is the minimum deletion from the original Hasse graph to stars oriented uniformly within each component. A greedy packing gives a list of length at most $4\delta$. On the paired side only the numbered order with the private-pair and height promises is given. The minimum deletion $\kappa$ to a forest of component diameter at most four satisfies $\delta(P)\le\kappa(LP)\le2\delta(P)$ for the cover lift. The paper gives examples attaining both bounds and explains the effect of adding shortcuts. The joint reduction retains binary replies in question order and charges the caller.
* **Minimum palette.** In `sec:local-supports` components that pass a polynomial test need no exponential search. Others use all subsets of their profile quotient. With $s$ the largest remaining profile count and $k$ the unrestricted minimum, the exact cost is polynomial in $2^s+(k+1)^k2^{k^2}+n$. Writing these specific lists in FPT time on the tree machine is equivalent to $2^s\le g(k)(n+1)^a$ for some function $g$ and constant $a$. A guarded algorithm on all orders retains the tranche 82 upper bound and attains the unrestricted minimum for $s\le16$ at degree zero and $s\le20$ at degree one. The finite examples at 17 and 21 need three colours and get four. General FPT discovery of the unrestricted minimum remains open.

The [proof map](../../lean/docs/hasse-jump.md#tranche-83-drafts), [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-83-replays) and [verification record](../../VERIFY-196.md#tranche-83-checks) track the new work. The 56-page [PDF](paper.pdf) remains at tranche 42 pending coordinator regeneration on bakkie.

## Tranche 84

* **Width.** An FPT algorithm for deciding Hasse treewidth at most $k$ on height-at-most-two orders, parameterized by the trial budget $k$, suffices for a simultaneous minimum-width tape and minimum-jump list. Negative queries are included.
* **Counting.** The pinned joint reduction sends just the numbered private-pair orders. Each has minimum deletion at most $2(b^2+1)$, with at most $b$ questions. The decoder receives the same binary words in the same order. This charges the reduction without assuming an efficient counter.
* **Expressions.** For a target $j=g(k)\ge k$ it suffices to bound the residual search on inputs where the guide exceeds $j$. The special case $j=k$ gives exactness on those families. Unrestricted minimum-palette FPT discovery remains open.

See the [formal endpoints](../../lean/docs/hasse-jump.md#tranche-84), [finite tests](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-84-replays) and [build evidence](../../VERIFY-196.md#tranche-84-checks).

## Tranche 85

**Which exact palette searches remain?** Let $k$ be the minimum palette in the chosen reading and $K$ the earlier combined guide's palette. Fix $e\ge 0$ and put $B=2^{K^2}(n+1)^e$. The new search can start with the input numbering or a computed linear extension. For every prefix of length $i$ of this reference, it keeps all ways of adjoining a subset of the next $h$ names when $2^h\le B$. Taking differences in pairs covers all intervals of every order whose prefixes occur among these sets. If an optimum has maximum delay $a$ and advance $c$ relative to the reference, $2^{\min(n,a+c)}\le B$ suffices.

[The reduction](../../lean/MathProofs/HasseJump/ExpressionCoreResidual.lean) proves that exact FPT discovery on all inputs is equivalent to generating such approximate leaf positions on connected inputs with distinct order profiles that fail a computable test. The generator on those inputs may choose a different reference. The machine tests components and their quotients, restores repeated profiles and assembles tapes without knowing $k$. For exactness, each local answer need only fit the global minimum. A uniform FPT generator on all remaining inputs is open.

[The combined search](../../lean/MathProofs/HasseJump/ExpressionCoreCombined.lean) retains the previous palette guarantee. With the computed linear extension it is exact when some optimum has every pair more than $r$ leaves apart forward comparable and $2^{2r}\le 2^{k^2}(n+1)^e$. This includes every numbering of a pentagon with a chain above its top. [The component version](../../lean/MathProofs/HasseJump/ExpressionCoreTails.lean) permits arbitrary interleavings and imposes the condition on the quotients of components missing the quick test.

[The lower bound](../../lean/MathProofs/HasseJump/ExpressionCoreDistance.lean) applies to both readings. Restrict the undirected adjacency matrix to a principal submatrix of order greater than $j$. If every pair of its rows differs in more than $j$ positions then more than $j$ colours are necessary. At a first fork with more than $j$ marked leaves, a repeated colour forces a second repeated colour among the distinguishing positions. The two difference sets are disjoint because the cover graph has no triangles. They cannot both fit at that fork.

The [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-85-replays) include two repaired guide failures, the Fano plane and the incidence order over the field of three elements. The [proof map](../../lean/docs/hasse-jump.md#tranche-85) links each formal statement to its source.

## Tranche 86

Sections 11.81–11.84 cover four steps in exact discovery for both readings of the cover graph. The [proof map](../../lean/docs/hasse-jump.md#tranche-86) links the twenty Lean files.

1. Fix membership on some names and a binary cut-rank threshold. Enumerate completions up to a cap, discarding the list on overflow. Doubling the cap on the empty assignment gives an exact search for a shortest minimum-palette tape in time polynomial in $n+C_k+(k+1)^k2^{k^2}$, where $C_k$ counts sides of rank at most the unknown minimum palette $k$.
2. On connected inputs of maximum degree $D$, a column basis confines the crossing edges and gives $C_j\le(n+1)^j2^{jD(D+1)+1}$. This yields polynomial decisions at each fixed $j,D$ even if only the component profile quotients satisfy the degree bound. The exponent can depend on $j$.
3. Delete isolates, leaves or one of two vertices with equal incoming and outgoing rows. On success, reverse the deletions to make a three-colour tape and use the earlier small-palette test to attain the minimum. This covers every numbering of the height-two half-graphs.
4. Theorem 11.148 reduces unrestricted discovery to generating partial traces for the hard supports of one optimum on the surviving connected orders. A support is hard when every trace on at most a fixed number of names has too many completions at the support’s own rank. No general FPT generator is known here.

The tranche 86 version of Section 11.85 gave a separate written example. Square grids with a path at a corner can survive the tests and force a hard support in every presentation, even at bounded degree and bounded palette. The obstruction concerns short identifying traces alone. The [three finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-86-replays) test the constructions and the counting argument.

## Tranche 87

Sections 11.85–11.88 concern finding a smallest palette for the directed or undirected cover graph from the numbered order.

- **Why short hints can fail.** Attach a path to a corner of a square grid. For any fixed trace allowance exponent and number of marked names, one can fix the square and lengthen the path. In both readings these height-two orders have maximum degree four, survive the earlier screen and force a hard support in every presentation. The [Lean theorem](../../lean/MathProofs/HasseJump/ExpressionCoreGridObstruction.lean) gives an explicit size threshold.
- **What can still be solved.** With a second allowance, [polynomial synthesis](../../lean/MathProofs/HasseJump/ExpressionCoreGridExactParts.lean) works for each fixed grid size and more generally under local bounds on the palette and two-step neighbourhoods of component profile quotients. When grid size varies, [writing the complete directory](../../lean/MathProofs/HasseJump/ExpressionCoreGridWriter.lean) of sides of rank at most the optimum cannot take FPT time on the tree machine.
- **How much information suffices.** For fixed $r$, [one phase](../../lean/MathProofs/HasseJump/ExpressionCoreGridSparse.lean) of the forks with two nonempty children suffices. Its supports can be chosen to number at most $\lfloor\max(0,n-1)/(r+1)\rfloor$. Only hard supports exceeding the second allowance need help. Even this task can require [arbitrarily long traces](../../lean/MathProofs/HasseJump/ExpressionCoreGridLong.lean) as the grid size varies. The existence of an FPT generator for these traces remains open.

The [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-87-replays) test the palette construction, completion counts, phase selection and union rounds.

## Tranche 88

**Exact palettes on varying grids.** Sections 11.90–11.91 give an FPT algorithm for a square of side $6h$ with $h\ge3$ and an arbitrary path at a corner. Both lengths can vary. The algorithm gets just the numbered order and works for either reading of its covers. This is the family where the [earlier obstruction](#tranche-87) applies. Even here, listing every side of rank at most the minimum palette would exceed the FPT bound on the tree machine.

Theorem 11.154 explains why a shorter list suffices. A pendant path can be shortened to four edges at every palette. At the last link acting on the four edges, one of two well-separated vertices has a colour untouched by this and all later links. Restoring the path from its tip uses this colour and makes each nonsingleton support meet the restored part in a suffix. The search tries prefixes of the greedy leaf deletion order. At most $36k^2+4$ names are left outside the required prefix on the grids, where $k$ is the minimum palette. The output attains $k$ without a claim about shortest length.

Corollary 11.155 gives a separate polynomial reduction to orders with no pendant path of five edges. It uses successive single-vertex deletions and restores the tape in reverse order. This implementation argument is written only. The [drafts](../../lean/docs/hasse-jump.md#tranche-88) cover structural shortening on the original cover matrix and direct search using the leaf order.

**Recovering both optima.** Theorem 11.49 in Section 11.18 reduces simultaneous recovery to deciding whether one more vertex increases the width. Only canonical incidence orders of prefixes of height-at-most-two inputs are needed. Small budgets and two tests on the retained sets remove further cases. The remaining promise asks which of two consecutive widths is correct. For arbitrarily large questions, even the preceding width, number of names, retained count and code size together can agree on opposite answers. The equivalence does not supply a general FPT decision procedure.

The [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-88-replays) test path replacement, support enumeration and the prefix scan. The last completed full Lean audit is [tranche 87](../../VERIFY-196.md#tranche-87-checks).

## Tranche 89

**Deciding consecutive widths.** In §11.19, Theorem 11.50 uses [Korhonen and Lokshtanov, Theorem 1](https://arxiv.org/pdf/2211.07154#page=3). On a height-at-most-two order the union of the strict matrix and its transpose is the entire undirected cover graph. Test it at budget $i$, including the negative branch. This answers every consecutive question in §11.18 without knowing a preceding prefix. Encoding a fixed binary machine, constructing its clock and simulating it in each cost model cost polynomial time in $2^{(i+1)^2}$ plus input size.

The joint algorithm on an arbitrary order of Hasse treewidth $w$ returns a minimum-jump list and a minimum-width tape with $2n+1$ records. Both checks succeed. The written bound is $2^{O((w+1)^2)}(n+1)^{O(1)}$. The sharper joint target $2^{O((w+1)\log(w+2))}(n+1)^{O(1)}$ remains open here. The incidence construction relates it in both directions to exact treewidth decision at the same rate on arbitrary graphs. The earlier list-only algorithm already achieves the sharper rate.

**Trees at the core.** Theorem 11.159 shortens arbitrary attached forests in polynomial time and restores expressions at unchanged palette. For a connected graph with nonempty 2-core of size $c$, it retains at most $6c$ names in the undirected reading or $31c$ in the directed reading. Together with the forest case this gives exact FPT discovery when each component's core size is bounded by a computable function of the optimum. This includes the varying squares of §11.92 with arbitrary trees at every vertex.

**Unrestricted discovery.** Theorem 11.160 adapts [Balabán's reduction for general graphs](https://arxiv.org/abs/2612.33509) to bipartite cover graphs. Opposite guards force groups to arrive together in the expression. Alternating roles put neighbouring item vertices in different positions. At each block boundary every temporary colour is occupied, so no item path can cross it. Recovering the blocks recovers a unary 3-partition. Both readings have minimum palette exactly 151 on yes instances and 152 on no instances. A 152-colour tape can be supplied in either case.

Corollary 11.161 makes unrestricted exact FPT discovery in the optimum equivalent to $\mathrm{P}=\mathrm{NP}$ in the ordinary deterministic bit model. An FPT ratio strictly below $152/151$ would also imply that equality. The lower bound applies to the concrete tree machine by polynomial simulation, hence to any proposal valid for every cost model. No separation of complexity classes is assumed. The earlier fixed-palette questions about generating sparse and signed packets are separate.

**Scope.** These are written arguments. The [draft proof map](../../lean/docs/hasse-jump.md#tranche-89) identifies the machine correctness, construction and extraction hypotheses. The [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-89-replays) cover bounded examples. The most recent completed full Lean audit remains [tranche 87](../../VERIFY-196.md#tranche-87-checks).

## Tranche 90

Section 13 (pages 188–193) gives a second way to solve the general decision problem in §11.19. Theorem 13.1 uses the characteristic method of Bodlaender and Kloks, as reviewed by [Althaus and Ziegler](https://arxiv.org/abs/1912.09144). The proof supplies the tree transitions and the [implementation](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_width_profiles_replay.py) uses the earlier separator trial for a guide. Both answers cost $2^{O((k+1)^3)}(n+1)^{O(1)}$ in the written analysis. This covers the consecutive and residual questions without a supplied decomposition. Theorem 11.50 retains the better quadratic exponent via [Korhonen and Lokshtanov](https://arxiv.org/pdf/2211.07154#page=3).

**Recovering both witnesses.** Theorem 13.3 needs just the bags from the first successful trial after $w$ failures. The [constructive search](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_width_witness_replay.py) keeps blocks of real bags behind the shortened sequences. The co-occurrence graph need not be maximal. A connected component meets the occurrence subtrees of all its exterior contacts. The subtree intersection property supplies a pivot. The resulting postorder has $2n+1$ records, measured width $w$ and enough information to run the tagged jump computation. The same extraction applies to a decomposition returned by the external algorithm.

**Checking a claim.** Theorem 13.4 retains both earlier verdict bits. The third requires validity and least width, independently of whether the list is optimal. The review recomputes the first passing guess and bounds its one height-two query by $5(w+1)$ even on a false report. The [five replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-90-replays) cover both recovery routes and the separate checks.

**Scope.** The [drafts](../../lean/docs/hasse-jump.md#tranche-90) include the reduced-word algorithm, join replacement, extraction from supplied bags and the cost of reviewing a message given a decision bound. The tree table and its FPT cost have no full Lean formalization. The sharper simultaneous bound $2^{O((w+1)\log(w+2))}(n+1)^{O(1)}$ remains open here.

## Tranche 91

**When the two minima fit the sharper time bound.** Section 14 (pages 193–201) uses $h$, the longest induced cycle length with a floor of three. Theorem 14.1 constructs a minimum-width tape and a minimum-jump list in $2^{O((w+1)\log(w+h+2))}(n+1)^{O(1)}$ time, including rejected budgets. The order matrix suffices. A [table on the guide](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_width_holes_replay.py) measures $h$ using selected degrees and connected components. The exponent reduces to $O((w+1)\log(w+2))$ for $h$ polynomial in $w+2$. Corollary 14.5 permits first removing vertices of degree at most two with fill and splitting at clique separators. This includes arbitrary subdivisions of graphs in the short-cycle class.

**Why short paths suffice.** For two full components of a minimal separator, Lemma 14.3 finds a single terminal in each component such that restoring any one separator vertex gives a path of at most $2h$ edges between those terminals. At every proper subset of the desired cut, branch on the interior of one shortest surviving path. This lists all separators of size at most $k$ using at most $n^2(2h-1)^k$ distinct outputs per prefix. The proof uses the [potential maximal clique method](https://arxiv.org/pdf/2610.19850#page=15). Each old bag generates just one successor. Add candidates from one or two separators and allow extra rows. A [component table](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_width_corridor_replay.py) selects compatible pivots and writes the tape. Pooling all pairs from all rows could make the width too large.

**Limits.** Lemma 14.6 gives $2^{\Omega(k^2)}$ small separators on connected height-two examples even after the reductions, with $n=2^{O(k)}$. Lemma 14.7 exhibits a Boolean lattice of dimension $m^3$ in a reachable profile table on a prescribed guide for $k+1=5m$. Both results concern explicit enumeration. Selective generation remains possible. For arbitrary graphs the quadratic exponent via the external algorithm in §11.19 is still the best bound given here.

**Verification.** The [Lean drafts](../../lean/docs/hasse-jump.md#tranche-91) state exact width decisions without input bags for a wide length limit and give a version with local geometric assumptions for shorter paths. They are **UNVERIFIED**. The metric derivation, measurement of $h$ and full cost proof remain on paper. See the [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-91-replays) and [verification record](../../VERIFY-196.md#tranche-91-checks).

## Tranche 92

**Counting before enumeration.** In [§15.1](paper.pdf#page=201) a vertex set $S$ separating two full components receives weight $f(S)(f(S)-1)$, where $f$ counts its full components. A table on a guide counts ordered choices of the two sides using binary integers. It can unrank the triples, certify the completeness of a distinct list of genuine small separators and choose between vertex orders before materializing the lists. If $Q$ is the largest number of minimal separators of size at most $k$ in a prefix, the decision time is $2^{O((k+1)\log(k+2))}(n+Q+1)^{O(1)}$, including rejection.

**Both optima.** Let $D_e$ be the least possible maximum, over vertices $v$, of the number of distinct edges covered by basis cycles through $v$ after exempting $e$ cycles of a binary cycle basis. [Theorem 15.1](paper.pdf#page=201) gives time
$$2^{O((w+1)\log(w+D_e+2))}(n+1)^{O(e+1)}.$$
The algorithm needs neither the basis nor $e$. One successful guide supplies an insertion order with $O((w+1)\log(n+1))$ outside neighbours at each prefix. For a small minimal separator, retain the basis cycles meeting it or those outside neighbours, excluding the exempt cycles. The contacts on each full side occupy at most $e+1$ components of the retained edges on that side. The actual rank loss on the crossing edges suffices in place of $e$. Guessing sets of centres and branching on one short path bounds the number of separators. Earlier bounds remain available on the same inputs.

**Where the difference matters.** The sharper bound holds at fixed Euler genus when the maximum degree and all but a bounded number of face lengths are polynomial in $w+2$. An elongated toroidal grid needs a long winding cycle in every basis, yet one exception suffices. The independent [contact packing test](paper.pdf#page=203) also handles chains of enlarged cycles where no fixed number of exceptions suffices. [Lemma 15.5](paper.pdf#page=205) gives a polynomial search for cycles of controlled load if an explicit cutoff is wanted. The [parallel arms](paper.pdf#page=207) still force too many small separators for unrestricted explicit enumeration.

**Verification.** The [module map](../../lean/docs/hasse-jump.md#tranche-92) distinguishes the rank, search and recovery drafts from the written construction of the trace identities, the guide count, basis exchanges and time bounds. The [eight replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-92-replays) include independent exhaustive comparisons. See the [verification record](../../VERIFY-196.md#tranche-92-checks).

## Tranche 93

**The layout bound.** Partition the vertices of the cover graph into blocks of size at most $p$ at the leaves of a binary tree. Each tree edge cuts the graph in two. Require that at most $t$ vertices, chosen on either side, meet all edges across that cut. The covering set may change from cut to cut. Edges inside blocks are unrestricted. For $K=k+1$, [Theorem 16.1](paper.pdf#page=208) decides width at most $k$ and produces a decomposition on success in time

$$
2^{O(K(t+1)^2+\min\{p,K\log(p+2)\})}(n+1)^{O(1)}.
$$

For a minimum-width tape of $2n+1$ records and a minimum-jump list, set $k=w$ and add $O((w+1)\log(w+2))$ to the exponent. This includes unsuccessful budgets. It gives the sharper simultaneous bound for $t=O(\sqrt{\log(w+2)})$ and $p=(w+2)^{O(1)}$. The exponent outside the polynomial factor is subquadratic in $w$ whenever $t=o(\sqrt w)$ and $\log(p+2)=o(w)$. The order matrix suffices. The algorithm tries the parameter choices in parallel and needs no layout.

**Two ways to use a block.** [Section 16.1](paper.pdf#page=209) selects just the prefix separators belonging to a hereditary family containing the bags of one optimal decomposition. Test the family on the original graph. One can choose an optimal decomposition with well-linked bags. Any such bag of size greater than $3t$ has at most $t$ vertices outside one block. This permits counting the selected separators directly with an extra counter in the table of §15.

For the time bound above, [§16.2](paper.pdf#page=213) constructs a guide with ordinary bags of size at most $5t+1$ and at most $p$ private vertices per additional leaf. [Section 16.3](paper.pdf#page=218) tests a proposed profile at such a leaf. One test guesses which private vertices occur on the retained tree and completes the attachment sets of hidden components to cliques. The other infers directions for missing vertices from their components after deleting one proposed bag. It allows several possible attachment sites when a component has no boundary vertex. The two tests give the two terms inside the minimum.

**Limits.** Both earlier parallel-arm families fit the sharper regime. [Lemma 16.7](paper.pdf#page=224) shows why filtering for well-linked separators alone is insufficient. With a biclique at each end there can be too many such cuts even in the sharper regime. On unrestricted height-two examples their number can reach $2^{\Omega(k^2)}$ for $n=2^{O(k)}$. This concerns explicit enumeration. The unrestricted sharper time bound remains open.

**Verification.** The [proof map](../../lean/docs/hasse-jump.md#tranche-93) gives the hypotheses of the drafts. The construction of the linked decomposition, the efficient guide, the full leaf tests and the time analysis remain written arguments. See the [seven replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-93-replays) and the [verification record](../../VERIFY-196.md#tranche-93-checks).

## Tranche 94

**Verification.** The [full library](../../lean/docs/hasse-jump.md#tranche-94) was compiled afresh on nibbles with Lean 4.35.0 at `-M24576` inside the lane's 12 GiB limit. The 87 drafts of tranches 88–93 needed 29 repairs: ambiguous names, two binders in an existential, projections to reduce, equations for empty cases and two well-founded recursions whose earlier case analyses did not type check. The statements are unchanged apart from two renamed declarations and two binder changes. The three audit roots compiled, and every axiom report of the full audit is one of `propext`, `Classical.choice` and `Quot.sound`. The build ran at the default trust level; no kernel replay was run, and the integration runs for the pull request have stayed queued.

**The two counts.** [Section 16.1](paper.pdf#page=210) counts the selected cuts of size above `3t` separately per block. For pairwise disjoint blocks this is an identity: a cut of that size keeps at most `t` names outside at most one block, so the selected cuts are the small cuts plus one disjoint part per block. The module `Detour.Select` proves this for arbitrary weights and candidate families, including the census weights on every prefix. The fast computation of either count remains on paper.

**Open.** The unrestricted sharper bound for both optima, which would improve exact treewidth decision on unrestricted graphs, remains open. The linked decomposition, the guide construction, the complete leaf procedures and the end-to-end time bounds of Section 16 remain written arguments.

## Tranche 108

[**Theorem 16.35**](paper.pdf#page=263) closes the gap between a feasible width and the finite certificates of Lemma 16.31. Starting from one open-linked tree, keep projections on every guide edge. A smaller incoming target may need extra copies before advancing. Total remaining fork count bounds the waiting, and zero padding at right terminals of empty mask lets comparisons compose into the reference target. The [binary search](../../lean/MathProofs/HasseJump/BagLeafWeaveComplete.lean) now has exact positive and negative answers.

[**Lemma 16.34**](paper.pdf#page=262) assembles all incoming trees at a site of arbitrary degree. With generated alphabets and minimum prices, the [direct scan](../../lean/MathProofs/HasseJump/BagLeafManyComplete.lean) is also complete, including at degree zero. The [directory count](../../lean/MathProofs/HasseJump/BagLeafManyCharge.lean) sums over the actual tuples and charges each incident adhesion separately. Both [optimization reports](../../lean/MathProofs/HasseJump/BagLeafWeaveOptima.lean) give minimum jump count, minimum Hasse width and a tape of length `2n+1`. The automatic binary guide finder may use a single bag containing all names.

[**Lemma 16.33**](paper.pdf#page=261) charges [all pairs of child offers](../../lean/MathProofs/HasseJump/BagLeafTraceFork.lean) at one binary fork from priced and indexed lists, including generation of the rules and the first labelled tapes. End-to-end machine time remains open for these searches. [**Lemma 16.36**](paper.pdf#page=265) reuses [one split tree](../../lean/MathProofs/HasseJump/BagLeafLayoutSweep.lean) at every lower threshold. Guide recovery at every leaf still has a separation hypothesis. The unrestricted sharper simultaneous bound remains open.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-108), [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-108-replays) and [build record](../../VERIFY-196.md#tranche-108-checks).

## Tranche 107

[**Lemma 16.31**](paper.pdf#page=257) removes both root-containment tests from positive binary reconstruction. The [direct reader](../../lean/MathProofs/HasseJump/BagLeafWeaveDirect.lean) takes both child trees to the same local fork, restores their hidden branches and fits the result to the outgoing target. The [origin theorem](../../lean/MathProofs/HasseJump/BagLeafWeaveOrigin.lean) accounts for the bags of all the chosen local derivations. With the compact lists, the [minimum-price scan](../../lean/MathProofs/HasseJump/BagLeafWeaveSearch.lean) accepts exactly the finite certificates specified in the lemma. The implication from a feasible global optimum to such a certificate is still open in Lean.

[**Lemma 16.32**](paper.pdf#page=259) bounds a first read by the number of distinct local cells, with equality on a family of isolated vertices. The [machine proof](../../lean/MathProofs/HasseJump/BagLeafTraceTime.lean) starts with the compiled table and produces a postorder tape. From a supplied coded list, [rule generation and labelled output](../../lean/MathProofs/HasseJump/BagLeafTraceLabels.lean) require polynomial algorithms for cell comparison and the local predicate. The cost of generating the original list, implementing these tests, composing trees and finding both optima remains open.

[**Section 16.19**](paper.pdf#page=260) derives a layout from a minor model and an explicit condition on unaffordable edges. It also gives local rounding, block alignment and a directory bound charging each intersection separately. Producing the model and edge condition by splitting and proving the full many-input algorithm remain open. The sharper simultaneous bound is still open in general.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-107), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-107-replays) and [build record](../../VERIFY-196.md#tranche-107-checks).

## Tranche 106

**[Generating the list](paper.pdf#page=252)** uses a single budget for a whole output profile. Edits of the mask consume the drop in a pair of set sizes. Ordered children divide the remaining budget. For output boundary size $a$ and mask prices at most $\mu$, Lemma 16.26 bounds the output factor by $2^{O((a+1)^2(\mu+\log(a+2)))}$ even counting duplicates. The [Lean list](../../lean/MathProofs/HasseJump/BagLeafCompact.lean) recovers the same root states as the exhaustive search for both specified inputs. The [machine proof](../../lean/MathProofs/HasseJump/BagLeafJournalTime.lean) records first predecessors given an encoded table.

**[Nested cuts](paper.pdf#page=253)** extend Theorem 16.25. In Theorem 16.27 a large guide intersection may instead have a small empty-mask price before improvement. Choose the least ordered separation at each such edge. After contracting the marked guide edges and splitting the graph, the remaining pieces can be placed back in the original bags. The [executable cuts](../../lean/MathProofs/HasseJump/BagLeafNestedPrice.lean) and their [preservation](../../lean/MathProofs/HasseJump/BagLeafNestedImprove.lean) are formalized. The layout argument is written.

**[High-degree bags](paper.pdf#page=256)** in Lemma 16.29 pay $\sum_{e\ni v}(a_e+1)^3$ for incident intersection sizes $a_e$. Corollary 16.30 groups components with the same neighbourhood, paying only once per distinct neighbourhood at the centre. This gives the sharper simultaneous bound for the second family of long arms in Lemma 16.28, without supplying a guide. These results are written proofs.

**Scope.** The [joint Lean reader](../../lean/MathProofs/HasseJump/BagLeafComposeReader.lean) uses a binary guide and a root condition at every fork. It recovers an accepted target and root by a fresh search on the corresponding induced region. Rejection is inconclusive. See the [proof map](../../lean/docs/hasse-jump.md#tranche-106), [tests](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-106-replays) and [checks](../../VERIFY-196.md#tranche-106-checks). The unrestricted sharper bound remains open.

## Tranche 105

**[Mask prices](paper.pdf#page=245).** In Lemma 16.23 the two open sides of a guide edge are separated after removing the mask. The smallest additional deletion, allowing deletion of endpoints, determines the alphabet. A strict majority of the private names receives the unused capacity. With maximum empty-mask price $\mu$, the exponent for a supplied guide is
$$
O\big((a+1)^2(\mu+\log(a+2))+\min\{m,K\log(m+2)\}\big).
$$
This allows $a=O(\sqrt{w+1})$ in the sharper regime when $\mu=O(\log(w+2))$ and bag size is polynomial in $w+2$.

**[First discoveries](paper.pdf#page=246).** A generated list with output depth at most $2a+1$ admits every local derivation for the two supplied roots. Lemma 16.24 separates the numbered closure from constructing its rule table. The input codes take $O((M+1)^4)$ space for a directory of $M$ states. The [reader](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_leaf_interior_replay.py) reconstructs a tree on demand and checks its exact position count before binarization.

**[Several exceptions](paper.pdf#page=249).** Theorem 16.25 needs no supplied guide. Each large intersection may be an almost-clique or admit deletion of $r$ names to a clique with at least $\max(2,r+1)$ full components outside the intersection, all measured after improvement at the true width. The algorithm guesses representatives in one bag and separates them by a multiway table. Layered examples permit unbounded $r$. One fewer full component can make completion raise width.

**Scope.** The [proof map](../../lean/docs/hasse-jump.md#tranche-105) distinguishes the exhaustive local directory from the full guide algorithm. The [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-105-replays) cover nested reconstruction and the two new criteria. The unrestricted sharper simultaneous bound remains open. See the [checks](../../VERIFY-196.md#tranche-105-checks).

## Tranche 104

**[Which roots survive a join?](paper.pdf#page=239)** Split the graph into two induced sides covering every edge. On their intersection give each position a load for the first side and the remaining room for the other. Treat an absent child separately from a true terminal with an empty mask. The [unions of passing roots](../../lean/MathProofs/HasseJump/BagLeafTwoSides.lean) are exactly the feasible root bags. The [reader](../../lean/MathProofs/HasseJump/BagLeafPairedReader.lean) recovers two trees. Independent repetitions admit a common refinement with at most $f+g-d$ forks, where $f,g$ count the two input trees and $d$ counts one unexpanded target.

**[Which arrows are forced?](paper.pdf#page=240)** On one fixed expansion a component outside a real bag is neutral when it avoids the boundary. Otherwise it must point towards every occurrence of its boundary names. The [arrow equivalence](../../lean/MathProofs/HasseJump/BagLeafArrowTest.lean) proves that an assignment exists exactly when a full row does. Every passing assignment realizes its proposed root. The converse can change the root by moving a whole component off the retained positions. With one isolated name, no boundary and room for that name only at the root, the full table permits either root. The arrows permit only the empty one.

**Why fewer loads suffice.** With intersection bound $a$ and room $r$, keep loads at distance at most $a$ from zero or $r$. Round upwards after each capacity test. In a suitable optimum at most one child can need the unused room of a given bag. The [Lean invariant](../../lean/MathProofs/HasseJump/BagLeafSlackRead.lean) holds simultaneously for every guide. The written algorithm uses this fact for the comparison at each projected position, even when it loses other feasible profiles. For a guide with $b$ bags of size at most $m$ and capacity $K$ it gives the bound

$$2^{O((a+1)^3+\min\{m,K\log(m+2)\})}(n+b+1)^{O(1)}.$$

**[Larger intersections.](paper.pdf#page=242)** At the true width $w$, suppose that in the improved graph every intersection larger than $a$ becomes a clique on deletion of at most one of its names. Split only at almost-cliques with two full components. Contracting the opposite component onto the exceptional name realizes the filled child as a minor and carries the promised guide to it. The written proof obtains both optima in the sharper time bound when $m$ is polynomial in $w+2$ and $a=O(((w+1)\log(w+2))^{1/3})$. The guide and parameters need not be supplied.

**Scope.** The [proof map](../../lean/docs/hasse-jump.md#tranche-104), [four finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-104-replays) and [checks](../../VERIFY-196.md#tranche-104-checks) distinguish the formal results from the written algorithms. Interior joins producing an outgoing profile, executable joint reconstruction, almost-clique splitting and the full time proofs remain to be formalized. The unrestricted sharper bound remains open.

## Tranche 103

**[Conditioned counts](paper.pdf#page=232).** Each row counts assignments on a subtree. For each side of the separator it stores the boundary traces of closed subsets. One partition and two extra bits suffice to determine those traces. Join rows with matching colours, combine compatible traces and count common names only once. The separator may touch its two full components in different children. Prescribed bits on the two enlarged sides select exactly the requested ordered triples, even for conflicting requests. The blocks must be pairwise disjoint. Taking no blocks and $b=k$ gives the unrestricted count $c_k(U)$ of Section 15.1.

There are at most $2\cdot8^a((n+1)2^a)^4(4(a+1)^a)^2$ stored rows for maximum bag size $a$. The [rank reader](../../lean/MathProofs/HasseJump/BagSelectUnrank.lean) counts the zero branch before choosing each successive bit. At most $2n+1$ counts suffice for one rank. [Projection](../../lean/MathProofs/HasseJump/BagSelectIndexed.lean) gives the same directory used to obtain both optima on a successful guide search. Large bags in that guide can make this expensive.

**[Composition without completing the intersections](paper.pdf#page=234).** In the written algorithm a partial candidate on the current bag records a position in each active child profile. It simultaneously builds the outgoing profile. First derivations recover a tree if the test succeeds. No whole-graph fallback is needed on the given guide. With $K=k+1$, $b$ guide positions, maximum bag size $m$ and maximum intersection size $a$, the written time bound is

$$2^{O((K+a)(a+1)^2+\min\{m,K\log(m+2)\})}(n+b+1)^{O(1)}.$$

For two sides with a common mask, subtracting the first word from the remaining capacity gives a target for the second word. [Lean](../../lean/MathProofs/HasseJump/BagProfileDual.lean) covers this one-group comparison, shortening and reconstruction.

**[Large intersections](paper.pdf#page=237).** The sharper bound for both optima follows if some binary guide has bag sizes polynomial in $w+2$ and every intersection larger than $a=O(\sqrt{\log(w+2)})$ is a clique after improvement at the optimum $w$. The algorithm needs neither the guide nor these parameters. Splitting the improved graph at clique separators leaves pieces with small crossing covers. On the bipartite example with two pendant edges, completing the remaining two-name intersection would increase the width.

**Scope.** The [proof map](../../lean/docs/hasse-jump.md#tranche-103), [four finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-103-replays) and [checks](../../VERIFY-196.md#tranche-103-checks) separate the Lean results from the written algorithms. Full profile composition in Lean, the arrow formulation, complete machine-time proofs and the unrestricted sharper simultaneous bound remain open.

| File | SHA-256 |
|---|---|
| [Source](paper.tex) | `9d341992b11189ae035947b8267c48075df064c76d5bf50a41585cbefd246fab` |
| [Paper](paper.pdf) | `808db2f29cbc249d8bdb4afe09849fd450f2564b7d0e82b394fcb051af8e897f` |

## Tranche 102

**[Prefix weights](paper.pdf#page=214).** Generate eligible offers directly inside a prefix. For each offer, count distinct components touching every separator name. With $f$ such components, the weight $f(f-1)$ counts ordered choices of two different ones. The two sides enlarged by the separator determine the triple, so the sum is at most $4^u$ on $u$ names. This screen still inspects rejected offers. The faster partition algorithm is implemented and tested separately in Python.

**[Reading a target](paper.pdf#page=228).** The reader accepts a prescribed root and a partial or complete union. It backtracks through small-bag messages, trims both trees to each forced union and restores optional components by a single extra branch. On $u$ names with $a$ outside the boundary and $h$ target forks, the full tree has at most $h((a+1)^{k+1}+1)(2u+3)+u+1$ forks.

**[Guide assembly](paper.pdf#page=229).** Complete the intersections along guide edges and solve each local graph at a root containing its incoming intersection. Each outgoing intersection can use its own host. A returned tree on $n$ names has at most $n+2b$ forks for a guide with $b$ forks. A local rejection is conclusive when the failing local graph has a checked minor model in the graph augmented by forced pairs. If this check cannot establish rejection, the algorithm tests the whole graph.

**[Both optima](paper.pdf#page=231).** Keep the first successful tree. Its bag subsets give a directory for the tape of $2n+1$ records. The Lean report uses the existing list producer. The written time argument can use the tape directly for the list. It attains the sharper simultaneous bound with a supplied polynomial-size guide, bag sizes polynomial in $w+2$ and maps passing at width $w$. These same maps work at every smaller budget. Automatic proposals can fail. The unrestricted sharper bound, general profile operations, a Lean partition counter and complete machine-time proofs remain open.

**[A single critical bag](paper.pdf#page=231).** Without supplied maps, first find the completed width $W$. At positive $W$ it suffices to certify one failing bag at $W-1$. Try a minimum vertex cover of the missing pairs in each incident adhesion, using connected components in the opposite region that touch the entire adhesion to build connected fibres. This written criterion covers a four-cycle and two disjoint paths where no system of maps for all bags exists at the optimum.

**Verification.** The [module map](../../lean/docs/hasse-jump.md#tranche-102), [eight finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-102-replays) and [checks](../../VERIFY-196.md#tranche-102-checks) cover 491 new declarations including 321 theorems, 9,050 axiom reports, a 1,457-module kernel replay over imported dependencies, 71 Python runs and two byte-identical 236-page builds.

| File | SHA-256 |
|---|---|
| [Source](paper.tex) | `0497f07d8262b3d503fcd49c23f5f08b3f1c70bf5c7062c54b86ae1477f4c689` |
| [Paper](paper.pdf) | `9468be5cb5b73650be39296f7ea41e1d8335da000c8f4b454621661355897cd8` |

## Tranche 101

**[Recovering a leaf](paper.pdf#page=222).** Give the reader a target and optionally an exact root bag. For each successful request it returns the expanded target, the retained bags and the full tree with all hidden branches attached. Earlier rows take precedence at a union. For each new join the reader recovers two compatible predecessors. Each unrestricted branch unfolds to at most $3^{|U|}|U|$ forks.

**[Substitution at guide tips](paper.pdf#page=222).** Hold every fork bag fixed and replace each tip by a tree whose root contains the intersection with its parent. On any linked covering guide this succeeds exactly at the widths feasible after completing the fork bags to cliques. This gives an exact test on the original graph for clique forks. A path of length two shows how even a fork within capacity can raise the required width.

**[A directional test](paper.pdf#page=224).** The masks below a bag force entire components off that bag. Keep just the smallest union for each attainable bag. One query on the extra components then recovers any partial row. The [directory](paper.pdf#page=225) answers those queries using $|U|$ layers of at most $|U|(|U|+1)^{k+1}$ entries each. It gives the same profiles and roots as the direct algorithm. To get all roots together, query each small bag once on the whole leaf.

**Scope.** This variant has a different proof from the arrow test. Witness reconstruction still uses the wide table. General profile operations through a guide, fast weighted prefix counts, end-to-end machine-time proofs and the unrestricted sharper bound for simultaneous recovery remain open. See the [module map](../../lean/docs/hasse-jump.md#tranche-101) and [four finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-101-replays).

**Verification.** The twenty new modules add 330 declarations and 197 theorems. The [record](../../VERIFY-196.md#tranche-101-checks) includes 8,829 axiom reports, kernel replay over the imported base, 63 Python runs and two identical 231-page builds.

| File | SHA-256 |
|---|---|
| [Source](paper.tex) | `c70c9ef5a90873a720299664007a8fd3c6a387d8db48ce219694d3688b3b3a75` |
| [Paper](paper.pdf) | `ff2c563a16717435651e6124d9883fd3996da6498996df1fdac4bacc1662f18f` |

## Tranche 100

**[The leaf catalogue, Lemma 16.5](paper.pdf#page=220).** Give the algorithm the graph on the leaf, the boundary and a width. It generates pruned shapes and typical words, decides the targets and returns exactly the feasible root bags. A common table of unrestricted hidden branches replaces the retained-set guess. An attachment requires every boundary name in that branch to be in the attachment bag. Positive repetitions and attachments can be combined at the same position.

**Comparison.** A step advancing only the proposed word duplicates the current bag without changing the row. A step advancing only the actual word uses closure under another copy. Thus shortening a group preserves all rows, including partial ones. On the whole graph, for any boundary, catalogue nonemptiness is equivalent to feasible width in the original forest model.

**Checks and limits.** The [sixteen modules](../../lean/docs/hasse-jump.md#tranche-100) add 420 declarations and 249 theorems. The [record](../../VERIFY-196.md#tranche-100-checks) covers fresh serial compilation at `-M24576`, 8,659 standard-only axiom reports, 1,408 kernel-replayed modules over imported dependencies, [59 Python runs](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-100-replays) and two byte-identical renders. The catalogue proves witness existence. Executable reconstruction, the directional alternative, integration through arbitrary guides, fast weighted counts and full machine-time bounds remain incomplete. The unrestricted sharper bound for simultaneous recovery remains open.

| File | SHA-256 |
|---|---|
| [Source](paper.tex) | `400c2dc4c5dc75a4b254bcb8d15bc85c76ab8cacb3fe73e737b6371316cc62c9` |
| [Paper](paper.pdf) | `fedaa89ca4ce19ccd04c0931e6d7754a3e10ad11ce08f1b3679f441245495096` |

## Tranche 99

**[Linked decompositions](paper.pdf#page=211).** The proof now handles a deficient bag anywhere in a binary tree. Rerooting inserts an extra fork. Its two copies shrink, and so do the two copies of the original occurrence directly below it. Comparing counts at the old positions proves a strict decrease even when several positions have the same bag. A minimum over feasible trees therefore gives a linked decomposition at the original bound. Starting at treewidth yields an optimum. The bipartite example in Section 16.1 explains why a decomposition that passes all the local tests can still have excess width.

**[Both outputs](paper.pdf#page=218).** The same optimal tree works for several layouts at once, so their lists can be intersected. The graph-only guide now supplies explicit blocks. Given $p\ge1$, success returns an extension with minimum jumps and an optimal decomposition on a $2n+1$ record tape. Failure excludes the layout promise at $t,p$. There is also a total version with an unrestricted fallback. The two forget counters recover the selected reference sum, which still enumerates the wide family.

**[The leaf table](paper.pdf#page=220).** For given retained names, required edges, masks and capacities, the table decides whether a retained tree can realize them. Each nonterminal load can repeat any positive number of times. The same $3^{|Z|}$ possible rows bound the union over all expansions. In finite comparisons, allowing repetitions turned 105 failing targets into successes.

**Verification and scope.** The [twelve modules](../../lean/docs/hasse-jump.md#tranche-99), umbrella and audit compiled with Lean 4.35.0 at `-M24576`. All 8,521 axiom reports used only subsets of the standard three. The [verification record](../../VERIFY-196.md#tranche-99-checks) covers the 1,392-module kernel replay over imported dependencies, [56 Python replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-99-replays) and two byte-identical 225-page offline builds. The complete leaf procedures, fast weighted counts and end-to-end machine-time proofs remain incomplete. The unrestricted sharper bound for simultaneous optimization remains open.

| File | SHA-256 |
|---|---|
| [Source](paper.tex) | `23e9d2e8ecbc1203da9ea37066aa4fd0f89cd617468e6020a1f5762427637723` |
| [Paper](paper.pdf) | `e86536f0322db2dd0052f770a9be2a50436645f805dc4981765f91a566090738` |

## Tranche 98

In [Section 16.2](paper.pdf#page=216), the input to `guide` is a graph and the budgets $t,p$. For symmetric graphs with $p\ge1$, a returned tree covers every edge, connects occurrences of each name and has ordinary bags of at most $5t+1$ names and additional leaves with at most $p$ private names. Failure rules out a layout with crossing cover bound $t$ and block bound $p$. The search can succeed even when the promise fails. Whenever a guide is returned, it gives a layout at cover budget $5t+1$ and block budget $p$.

The first test uses residual arcs to find a minimum additional cut for each admissible colouring or certify that none fits the budget. The second grows one vertex at a time and retains the protected marks with their deletion set. The recursive charge counts assignments, generated unit arcs, inspections, unwinds and deletion-tree visits. Machine costs for the whole program and the sharper adjacency-list bound remain separate.

In [Section 16.1](paper.pdf#page=210) exchanging a region across a minimum separator pays for the added names on both sides of a bag. The construction treats a binary decomposition rooted at a deficient bag. The global choice of an optimum satisfying the separation inequality at all bags, the complete leaf algorithms, fast counts and end-to-end bounds remain outstanding. The unrestricted sharper simultaneous bound is open.

See the [proof map](../../lean/docs/hasse-jump.md#tranche-98), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-98-replays) and [verification scope](../../VERIFY-196.md#tranche-98-checks).

## Tranche 97

[Section 16.2](paper.pdf#page=211) now follows the call tree through to a layout. Given a symmetric graph, a tree of calls in which each omitted component is confined yields a usable guide. Each vertex belongs to the region of its highest occurrence. Ordinary bags contribute singletons, private leaves contribute their private blocks, and empty regions disappear. For $p\ge1$ the result has block size at most $p$ and crossing covers of size at most $5t+1$. The empty graph uses one empty leaf. The same block family can be used for selection and the weighted count.

The first test has exactly $3^{|W|}$ colourings before filtering. A cut need only use additional names in $U\setminus W$, with budget $t-|Z|$ after deleting marks $Z$. The reference search enumerates affordable cuts. A separate criterion describes the source side of a split-vertex cut, and the two-test budget counts residual search allowances and deletion-tree visits. The [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-97-replays) compare exhaustive cuts with split-vertex flow, including proper induced regions.

[Section 16.1](paper.pdf#page=209) separates the numerical descent of the bag counts from the disjoint paths and modified decompositions needed to apply it. The latter, verification of the flow implementation and its cost, complete leaf procedures, fast counts and end-to-end time bounds remain outside the proofs. The unrestricted sharper bound remains open. See the [proof map](../../lean/docs/hasse-jump.md#tranche-97) and [verification record](../../VERIFY-196.md#tranche-97-checks).

## Tranche 96

**Verification.** The [five new modules](../../lean/docs/hasse-jump.md#tranche-96) compiled afresh on nibbles with Lean 4.35.0 at `-M24576` with warnings as errors inside the lane's 12 GiB limit, as did the changed umbrella and the full audit. The audit swept 28,382 declarations in 1,295 project modules, including 20,069 theorems, and only `propext`, `Classical.choice` and `Quot.sound` occurred. The kernel then replayed every object of the library, the companion modules and the three audit roots over the imported external base of the second fresh replay of tranche 95: 30,251 constants including 21,518 theorems, of which 29,963 were checked by the kernel and 122 were repeated theorem entries. The fresh replay from an empty environment was not repeated. The [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-96-replays) and the 46 earlier replays passed. The [checks](../../VERIFY-196.md#tranche-96-checks) give the logs and the limits.

**The guide search.** [Lemma 16.4](paper.pdf#page=212) pads the boundary to `4t+1` marks, finds a set of at most `t` names by one of two tests and recurses on the residual components. `First` and `Second` are the two tests, and `Layout.tests` shows that a layout with blocks of at most `p` vertices makes one of them succeed in the induced graph, by the centroid of the tranche 95 modules: at a fork the cover of a branch is the cut of the first test with its own marks deleted, and at a leaf the marks off the cover either fit in one side of the first test or leave `2t+1` protected marks for the second test, whose residual components the cover confines to the block. The deletion tree of the second test is specified by `Grows`, with `deleteFind` as a finder; `Grows.sound` and `Grows.complete` show that it returns exactly solutions up to subsets, and `Grows.visits` bounds its nodes by `(t+1)(p+1)^t`. `First.set_budget`, `Solution.set_budget`, `First.child`, `Second.child` and `tests_budget` give the bag of at most `5t+1` names, the residual components of at most `3t` marks with child boundaries of at most `4t` names, and the private components of at most `p` vertices. A `Call` is one call of the search; `Call.bound` bounds the nonterminal calls of a tree on `U` with boundary `B` by `|U \ B|`, `Call.children_bound` the children of a call by `|U|`, and `Layout.restrict` passes the layout promise to induced subgraphs. `Call.exists` shows that from a layout the search builds a tree of calls from the empty boundary: the deleted names of the successful test are chosen inside the current set and every component that is not a private leaf gives a child on a strictly smaller set, so the search never certifies failure when a layout exists.

**Open.** The recovery of a usable guide from the tree of calls, the enumeration of the colourings and cuts of the first test, the linked decomposition of Section 16.1, the complete leaf procedures of Section 16.3, the fast counts and the end-to-end time bounds remain written arguments. The unrestricted sharper bound for both optima remains open.

## Tranche 95

**Verification.** The [three new modules](../../lean/docs/hasse-jump.md#tranche-95) compiled afresh on nibbles with Lean 4.35.0 at `-M24576` with warnings as errors inside the lane's 12 GiB limit, as did the changed umbrella and the full audit. The audit swept 28,235 declarations in 1,290 project modules, including 19,962 theorems, and only `propext`, `Classical.choice` and `Quot.sound` occurred. The kernel then replayed every object of the library, the companion modules and the three audit roots: once over the imported external base, and once from an empty environment through `Init`, `Lean` and Mathlib. On this toolchain `lean --trust=0` does not send imported declarations to the kernel; both replays use `Lean.Kernel.Environment.replay` on the stored objects. The fresh run checked 792,532 of the 798,311 external constants; the 733 unsafe and 4,029 partial ones were added without checking, and 1,017 repeated theorem entries passed the equality test of the replay function.

**The centroid, the covered cut and the branching.** [Lemma 16.4](paper.pdf#page=210) chooses a centroid of a layout with `4t+1` marks. `Tree.centroid` proves that the descent into a child with more than half of the marks stops at a node whose upper side and children hold at most half each. With `4t+1` marks, `Centroid.edge` shows that at a fork centroid one branch has between `t+1` and `2t` marks and the edge into it has at most `3t` marks on the near side, `fork_not_root` excludes the root, and `leaf_marks` with `leaf_choice` give the `2t` marks above and the `2t+1` marks inside a leaf centroid. `Guards.separate` shows that the complement of a cover of the crossing edges joins no name of one open side to a name of the other, so the cover is among the vertex cuts of the first test. `Spread.must_delete` shows that every solution of the second test deletes an unprotected member of a set of `p+1` vertices grown from a protected mark.

**Open.** The guide search itself, its budget arithmetic, the bound on its number of calls, the linked decomposition of Section 16.1, the complete leaf procedures of Section 16.3, the fast counts and the end-to-end time bounds remain written arguments. The unrestricted sharper bound for both optima remains open.
