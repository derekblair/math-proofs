# Counting minimum-jump extensions at height two

[Paper](../../preprints/hasse-jump-treewidth/paper.pdf) · [Source](../../preprints/hasse-jump-treewidth/paper.tex) · [Verification](../../VERIFY-196.md) · [Research note](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md) · PR #196

**Tranche 108 · PARTIAL · Lean verified on bakkie, kernel replay passed.** The [64 new modules](#tranche-108) prove exact width and recovery of both optima by the binary and arbitrary-degree scans, polynomial machine cost at one indexed binary fork and guide recovery on certain terminal pieces. See the [checks](../../VERIFY-196.md#tranche-108-checks).

**Historical checkpoint, tranche 107 · PARTIAL · Lean verified on bakkie, kernel replay passed.** The [35 new modules](#tranche-107) cover sound binary reconstruction without root containment, labelled local reads, conditional layout extraction and many-input bounds. See the [checks](../../VERIFY-196.md#tranche-107-checks).

**Historical checkpoint, tranche 106 · PARTIAL · Lean verified on bakkie, kernel replay passed.** The [25 new modules](#tranche-106) give a bounded list with complete local root coverage, minimum-price cuts, a first-predecessor journal and a restricted joint guide reader. See the [checks](../../VERIFY-196.md#tranche-106-checks).

**Historical checkpoint, tranche 105 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [eighteen new modules](#tranche-105) address a complete reference directory, two input expansions from one read, mask-dependent rounding and machine time for numbered rules. See the [checks](../../VERIFY-196.md#tranche-105-checks).

**Historical checkpoint, tranche 104 · PARTIAL · Lean UNVERIFIED.** The [30 new modules](#tranche-104) address the final join, the arrow equivalence and a smaller load alphabet. Individual builds passed for 29 modules. The last module and combined audit were deferred at that checkpoint. See the [checks](../../VERIFY-196.md#tranche-104-checks).

**Historical checkpoint, tranche 103 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [18 new modules](#tranche-103) add 361 declarations including 241 theorems. They count and read ordered triples by rank on a guide, bound the input products and reconstruct a joined block at complementary targets. The [checks](../../VERIFY-196.md#tranche-103-checks) cover 9,223 axiom reports and a 1,475-module kernel replay over imported dependencies.

**Historical checkpoint, tranche 102 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [29 modules](#tranche-102) add 491 declarations and 321 theorems. They read leaf witnesses from small bags, compute bounded prefix weights and recover both optima by adaptive guide search. The [checks](../../VERIFY-196.md#tranche-102-checks) cover 9,050 axiom reports and a 1,457-module kernel replay over imported dependencies.

**Historical checkpoint, tranche 101 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [twenty modules](#tranche-101) add 330 declarations and 197 theorems. They return leaf witnesses, characterize substitution at fixed guide forks and recover the same catalogue by a directional scan over small bags. The [checks](../../VERIFY-196.md#tranche-101-checks) cover all 8,829 axiom reports and a 1,428-module kernel replay over imported dependencies.

**Historical checkpoint, tranche 100 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [sixteen modules](#tranche-100) add 420 declarations and 249 theorems. They prove the first leaf decision, including hidden branches, profile comparison, enumeration and the exact root projection. The [checks](../../VERIFY-196.md#tranche-100-checks) cover all 8,659 axiom reports and kernel replay over imported dependencies.

**Historical checkpoint, tranche 99 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [new proof](#tranche-99) obtains a linked decomposition at every feasible width. It discharges the extra premise for selective recovery and allows intersecting layouts. The [checks](../../VERIFY-196.md#tranche-99-checks) also cover two counters and the retained tree with positive repetitions. The full leaf and time bounds remain incomplete.

**Historical checkpoint, tranche 98 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [new modules](#tranche-98) follow a minimum split cut through the recursive guide and use separator exchange to compare both copies at a deficient root. See the [checks](../../VERIFY-196.md#tranche-98-checks).

**Historical checkpoint, tranche 97 · PARTIAL, Lean verified on nibbles, kernel replay passed.** The [proof map](#tranche-97) follows a tree of calls through guide recovery, disjoint layout blocks and the selective count. It also covers the two test enumerations, the split graph and the numerical descent in Section 16.1. See the [verification record](../../VERIFY-196.md#tranche-97-checks).

**Historical checkpoint, tranche 96 · PARTIAL · Lean verified on nibbles, kernel replay passed.** [Five new modules](#tranche-96) prove the two tests of the guide search and their success from a layout, the deletion tree of the second test with its node bound, the budget of the two tests, the call bound and the existence of a tree of calls from a layout. The kernel replayed every object of the library and of the three audit roots over the imported base. See the [checks](../../VERIFY-196.md#tranche-96-checks). The recovery of a usable guide from the tree of calls, the linked decomposition, the complete leaf procedures, the fast counts and the end-to-end time bounds remain written, and the unrestricted sharper bound remains open.

**Historical checkpoint, tranche 95 · PARTIAL · Lean verified on nibbles, kernel replay passed.** [Three new modules](#tranche-95) prove the centroid argument of the guide construction, the separation of the two open sides of a covered cut, and the branching rule of the second guide test. The kernel replayed every object of the library and of the three audit roots, first over the imported base and then from an empty environment through `Init`, `Lean` and Mathlib. See the [checks](../../VERIFY-196.md#tranche-95-checks). The unrestricted sharper bound remains open.

**Historical checkpoint, tranche 93 · PARTIAL · Lean UNVERIFIED at that checkpoint.** [Eight drafts](#tranche-93) address hereditary selection, binary layouts, weighted checks, recovery and local directions on a tree. The [written bound](../../preprints/hasse-jump-treewidth/README.md#tranche-93) uses two tests for large leaves. The [checks](../../VERIFY-196.md#tranche-93-checks) leave the last complete Lean audit at tranche 87.

**Historical checkpoint, tranche 92 · PARTIAL · Lean UNVERIFIED.** [Seven drafts](#tranche-92) connect binary tests on contacts and counted prefix lists to both optima. The [paper](../../preprints/hasse-jump-treewidth/README.md#tranche-92) derives the tests from a cycle basis with exceptions. The [static and finite checks](../../VERIFY-196.md#tranche-92-checks) leave the last complete Lean audit at tranche 87.

**Historical checkpoint, tranche 91 · PARTIAL · Lean UNVERIFIED.** The [29 drafts](#tranche-91) now include bag generation, coverage and width decisions without supplied bags. The [faster version](../../preprints/hasse-jump-treewidth/README.md#tranche-91) still requires the metric argument and full cost proof. See the [checks](../../VERIFY-196.md#tranche-91-checks). The last full kernel replay remains tranche 87.

**Historical checkpoint, tranche 90 · PARTIAL · Lean UNVERIFIED.** The [new map](#tranche-90) connects load reduction and join proofs to extraction from numerical bags and a third verdict bit. The [full algorithm](../../preprints/hasse-jump-treewidth/README.md#tranche-90) has a written proof and two executable recovery routes. See the [checks](../../VERIFY-196.md#tranche-90-checks). The last full kernel replay ends at tranche 87.

**Historical checkpoint, tranche 89 · PARTIAL · Lean UNVERIFIED.** The [new map](#tranche-89) separates a clocked simulation and local palette lemmas from the [written algorithms and reduction](../../preprints/hasse-jump-treewidth/README.md#tranche-89). The [last full kernel replay](../../VERIFY-196.md#tranche-87-checks) predates both tranches 88 and 89. Earlier entries describe their own checkpoints.

**Historical checkpoint, tranche 88 · PARTIAL.** The [new proof map](#tranche-88) covers shortening pendant paths, exact minimum-palette discovery for varying squares with a corner path and a reduction of simultaneous optimum recovery to consecutive widths. These are written results with **unverified Lean drafts**. The [last full kernel replay](../../VERIFY-196.md#tranche-87-checks) predates the additions. Both general algorithms were open at that checkpoint.

```lean
import MathProofs.HasseJump

open HasseJump HasseTreedepth Param in
example (M : CostModel)
    (hmin : FPTComputable M heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    FPTComputable M posets (fun P : Poset => P.code.count) :=
  fpt_of_w1_of_minJump M hmin
```

**The counting side of the note is proved.** The minimum-jump extensions of the two-level lift of a strict order are as many as the linear extensions of the order; the lift has height two, a known optimum and a unique optimal bump set; its Hasse diagram has treedepth at most twice the original; the lift of a coded poset is computed in polynomial time in every cost model. Hence counting minimum-jump extensions is W[1]-hard under FPT Turing reductions on posets of height two, in the treedepth of the Hasse diagram. The cost model, the tree machine, W[1] and the corollary `fpt_of_w1` of the Hasse-treedepth family are imported from [PR #191](hasse-treedepth.md) and gain no law. **The finding side is partly proved** (tranches 2 to 10): the objective of the preorder dynamic programme (the path-block lemma in labeling form), the gluing of labelings along a bag, the states and the recurrence, the bridge between positions and elements; the four steps of the recurrence preserve the invariant of the tables, and on a schedule of an elimination forest of the covers the programme's value is the greatest number of bumps (`run = maxBumps`, `HasseJump.run_eq_maxBumps`). A bag of `b` positions has at most `b^b 4^b` states (`HasseJump.length_allStates_le`), and the programme on a coded input, with its universes of states computed, runs in every cost model in time `C ((d+6)^(2d+8) + 1)^E (s+1)^E` and is FPT in the depth `d` of the elimination-forest schedule given with the input (`HasseJump.runSched_time`, `fpt_runSched`). With nonnegative integer weights the scheduled algorithm recovers an optimal bump set. The binary recovery bound uses the same depth dependence with weights included in the coded size. The proposed bound in Hasse treewidth alone now includes the search for a successful guess and awaits verification. Signed cancellation counts feasible sets in a finite family. The signed bag recurrence and the proposed machine costs of the pruned and full-window separator algorithms await verification. The cost bounds for supplied expressions and for returning a tree of bags also await verification. The proposed derivation of thin Hitting Set hardness from ETH in tranche 56 also awaits verification.

## Definitions

All names are in `HasseJump`; the umbrella [Mathproofs.lean](../Mathproofs.lean) imports the family through [MathProofs/HasseJump.lean](../MathProofs/HasseJump.lean).

* **Bumps and jumps** ([Basic.lean](../MathProofs/HasseJump/Basic.lean)). `bumps lt w` counts the consecutive pairs `a, b` of the list `w` with `lt a b` (`bumps_cons_cons`, by `rfl`); a list with two elements or more has fewer bumps than elements (`bumps_le_length_sub`). `jumps lt w` is `w.length - 1 - bumps lt w`.
* **Positions** ([Basic.lean](../MathProofs/HasseJump/Basic.lean)). `posUnder w` is the index map of a list; `listUnder pos n hsurj` places the element of position `k < n` for a map that reaches every position. `Dense n f` says that `f` is injective, onto `{0, …, n-1}` and bounded by `n`. `nextOf w x` is the element after `x` in `w`. The two readings of an extension are inverse: `listUnder_posUnder`, `posUnder_listUnder`, and the dense position maps respecting `lt` are as many as the extensions (`extPosEquiv`, `card_extPos`). The bumps of a list without repetitions are counted by the elements whose successor is above them (`bumps_eq_card_filter`) and, for an extension of the whole type, by the size of its bump set `bumpSet lt pos` (`bumps_eq_card`).
* **The lift** ([PairLift.lean](../MathProofs/HasseJump/PairLift.lean)). `LiftRel P` relates `(a, false)` to `(b, true)` when `a = b` or `P a b`. It is irreflexive and transitive for every `P` (`liftIsStrictOrder`), since no two of its steps compose (`liftHeightTwo`), and its covers are its steps (`covers_lift`). `Packed pos` says that every private pair is consecutive.
* **Minimum-jump extensions** ([Counting.lean](../MathProofs/HasseJump/Counting.lean)). `maxBumps R S` is the supremum of the bumps over the extensions of `S`; `minJumpExts R S` is the set of extensions attaining it, `minJumpCount R S` its size. Among extensions of a fixed set the most bumps are the fewest jumps (`mem_minJumpExts_iff_jumps`). `minJumpCountCode P` is `minJumpCount P.rel univ` for a code.
* **The problem** ([Hardness.lean](../MathProofs/HasseJump/Hardness.lean)). `heightTwoTd` is the parameterized problem of the posets of height at most two, with the treedepth of the Hasse diagram as parameter and the number of elements as size, on the subtype of `Poset`.

## What is proved

| Claim | Lean |
|---|---|
| At most one bump per element of the lift | `bumpBound` |
| Maximum bumps force the private pairs to be consecutive | `packedOfMax`, `packedOfMaxOrder` (the rank is the number of elements strictly below, `predRank`; a permutation cannot raise every rank, `permutationIdentity`) |
| Packed orders have the maximum bumps | `maxOfPacked` |
| Reading the lower copies of a packed order | `packedOrderIff`, `densePackedReconstruct`, `expandDense`, `collapseDense` |
| The exact bijection of the note, in the library's terms | `orderEquiv`, `bumpPosEquiv` |
| **Parsimonious lift** | `maxBumps_lift`, `minJumpCount_lift`: `minJumpCount (LiftRel (Covers lt)) univ = extCount lt univ` |
| Known optimum | `jumps_minJumpExts_lift`: every minimum-jump extension of the lift has `card V - 1` jumps |
| Unique optimal bump set | `nextOf_minJumpExts_lift`: every lower copy is followed by its own upper copy |
| Comparisons are chains of covers; extensions of the order and of its covers coincide | [Covers.lean](../MathProofs/HasseJump/Covers.lean): `transGen_covers`, `pairwise_covers_iff`, `exts_covers`, `extCount_covers` |
| Height of the lift | `heightLE_lift`: at most two |
| Treedepth of the lift | [Treedepth.lean](../MathProofs/HasseJump/Treedepth.lean): `liftForest`, `treedepthLE_lift`: at most twice; every graph has treedepth at most its number of vertices, `treedepthLE_card` |
| The lift of a code | [Codes.lean](../MathProofs/HasseJump/Codes.lean): `liftCode`, the copies of `v` are `2v` and `2v + 1` (`copy`, `copyE`); `liftCode_isPoset`, `height_liftCode`, `td_liftCode` |
| Minimum-jump counts commute with relabeling | `minJumpCount_map` |
| Parsimony on codes | `minJumpCountCode_lift`: `minJumpCountCode (liftCode P) = P.count` |
| The lift in polynomial time, every cost model | `pts_liftRows`, `pts_ofRows`, `pts_liftCode`, `pts_liftPoset` |
| **The corollary** | `fpt_of_w1_of_minJump`, `fpt_of_w1_of_minJump_tree` |

## The corollary

`fpt_of_w1_of_minJump M hmin` composes three facts in every cost model `M`: the lift is computed in polynomial time with parameter at most `2 (td + h)` and size at most twice the original (`heightTwoTd_param`, `heightTwoTd_size`); the count of the poset is the count of the lift; and a time bound is carried along a map with polynomial time, bounded parameter and bounded size, with the monotone majorant `sup f` of the bound in place of the bound. The resulting bound is `(C' + sup f (2k) · 3^c) · (|P| + 1)^(c' + c)` with `k = td + h`. `fpt_of_w1_of_minJump_tree` states it on the tree machine. Treewidth is at most treedepth, so the hardness holds with the treewidth of the Hasse diagram as parameter too (`fpt_of_w1_of_minJump_tw`).

## The algorithm side (tranche 2)

Four modules under [lean/MathProofs/HasseJump/](../MathProofs/HasseJump/), all in `HasseJump`, import nothing new from the Hasse-treedepth family beyond the four already imported. They formalize the algorithm half of the note as far as it is proved: the objective of the programme, the gluing of labelings along a bag, the states and the recurrence, and the bridge between the programme's positions and the elements.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `Selection` | 899 | 117 | 106 | selections, labelings, feasibility; bump arcs of a dense position map are feasible; every feasible selection is below the bumps of a linear extension; the optimum is the greatest size of a feasible selection |
| `Glue` | 297 | 54 | 47 | level, base and offset of a value; two labelings with the same levels on a bag glue (`exists_glue`) |
| `Program` | 383 | 99 | 48 | states, tables, schedules; `allStates`, `init`, `forgetTab`, `join`, `arcStep`, `arcsFold`, `nodeTab`, `store`, `run` |
| `Correct` | 372 | 70 | 58 | `codeL`, `inBits`, `outBits`, `stateOf`; a code counts itself and is one of the programme's codes; it orders the bag as the labeling does; `Real`, `Correct` |

* **The objective** ([Selection.lean](../MathProofs/HasseJump/Selection.lean)). A *selection* `S` (a Boolean relation of required bumps) is *feasible* for a relation `cov` of arcs when it is inside `cov`, at most one selected arc enters and one leaves every element, and some labeling `lam` is equal on the selected arcs and strictly increasing on the others (`Feasible`, `LabelOk`). For the covers `coversB lt` of a strict order: the bump arcs `selOf lt pos` of a dense position map respecting `lt` are feasible (`selOf_feasible`; the labeling subtracts from every position the number of bump arcs ending at or before it, and along an unselected cover the positions grow by more than that number, or the cover would contain an intermediate element or be a bump); a feasible selection is below the bumps of a linear extension (`feasible_realized`, the extension lists the levels of a labeling in order, each level by `chainList`, which puts a minimal element first, alone or with its successor); so the greatest size of a feasible selection is the greatest number of bumps (`exists_feasible_of_maxBumps`, `cardRel_le_maxBumps`). This is the note's path-block lemma in its third form, and what the programme maximizes.
* **Gluing** ([Glue.lean](../MathProofs/HasseJump/Glue.lean)). `lvl B lam v` is the number of bag elements weakly below `v`, `base` the greatest bag value weakly below `v`, `off` the number of elements above that base up to `v`. If `lam₁` and `lam₂` have the same levels on a bag `B`, and regions `R₁`, `R₂` meeting only in `B`, there is a labeling of everything that orders `R₁` as `lam₁` and `R₂` as `lam₂` (`exists_glue`): every value moves to `M · lvl v + off v`, the second side shifted by `N + 1` when its offset is positive so that ties with bag elements are kept. This is the join step of the recurrence.
* **The programme** ([Program.lean](../MathProofs/HasseJump/Program.lean)). A state on a bag of `b` positions is a self-consistent code (`g p` counts the positions weakly below `p`) with one selected incoming and one outgoing bit per position; `allStates b` is the universe of states. On a *schedule* (every vertex with its ancestor chain from the root, children before parents), `nodeTab` joins the forgotten tables of the children (`join`: for every state of the universe, the best sum of a compatible pair — equal codes, no slot used twice) and introduces the arcs between the vertex and its ancestors (`arcStep`: unselected when the code of the tail is below the code of the head; selected when the codes are equal and the slots are free); `run` folds over the schedule and sums the maxima at the roots. The audit runs it on elimination-forest schedules of the three-chain (2), the antichain (0), the V (1), the three-star (1), the diamond (2) and the four-chain (3).
* **The bridge** ([Correct.lean](../MathProofs/HasseJump/Correct.lean)). On a bag without repetitions the code `codeL B lam` of a labeling counts itself (`cnt_codeL`), so it is one of the programme's codes and the state `stateOf S B lam` of a selection with a labeling is one of the programme's states (`stateOf_mem_allStates`); the code orders the bag elements as the labeling does (`codeL_mono`); a code of a longer bag recomputed below a position is the code of the bag (`cnt_codeL_append`, the `forgetTab` step); the selected bits are the selected arcs (`inBits_getD`, `outBits_getD`). `Real` and `Correct` state the invariant of the tables.

The preservation of `Correct` by the four steps and `run = maxBumps` on a schedule of an elimination forest are proved in tranche 3 (next section); tranche 4 bounds the number of states, and tranche 9 proves weighted correctness.

## The correctness of the programme (tranche 3)

Two modules under [lean/MathProofs/HasseJump/](../MathProofs/HasseJump/), both in `HasseJump`, importing nothing new. They prove that the steps of the recurrence preserve the invariant of the tables and that the programme computes the greatest number of bumps on a schedule of an elimination forest.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `Steps` | 1,248 | 114 | 98 | `init_correct`, `forgetTab_correct`, `arcStep_correct`, `join_correct`; `Apart`, `exists_glue_real`, `real_addArc`, `real_removeArc`, `merge_stateOf` |
| `Run` | 1,939 | 190 | 150 | `Chain`, `IsSched`; trees of a schedule; `joinFold_correct`, `arcsFold_correct`; `store_correct`; `cardRel_le_run`, `run_le_maxSel`, `run_eq_maxSel`, `run_eq_maxBumps` |

* **The steps** ([Steps.lean](../MathProofs/HasseJump/Steps.lean)). Two relations of arcs are *apart* with respect to a bag `B` (`Apart`) when no arc is in both and every element carrying arcs of both is in `B`. The empty table `init U` is correct for the relation `noArcs` with no arcs (`init_correct`). If `T` is correct for `E` on `B ++ [c]` then `forgetTab T` is correct for `E` on `B` (`forgetTab_correct`): the code of a labeling on `B` is its code on `B ++ [c]` (`forget_stateOf`). If `T` is correct for `E` on `B`, where `B[pa] = u`, `B[pb] = v` and `E u v = false`, then `arcStep U pa pb T` is correct for `addArc E u v` on `B` (`arcStep_correct`): an entry of the step is an entry of `T` with the arc unselected, which stays realized (`real_of_sub`), or an entry whose state has the arc selected, whose selection gains the arc (`real_addArc`: the codes of `pa` and `pb` are equal, so the old labeling ties `u` and `v`, and the two slots are free); an old selection is covered as before, and one that uses the new arc comes from the selection without it (`real_removeArc`), whose slots are free in exactly the step's states. If `T₁` is correct for `E₁` and `T₂` for `E₂` on `B`, and `E₁`, `E₂` are apart, then `join U T₁ T₂` is correct for `unionR E₁ E₂` (`join_correct`): two realized selections with compatible states (equal codes, no slot used twice) are jointly realized for the union of the relations by the glued labeling of `exists_glue`, with the code of the first (`exists_glue_real`), and the state of the union is the merge of the two (`merge_stateOf`).
* **Schedules** ([Run.lean](../MathProofs/HasseJump/Run.lean)). `Chain parent x a` says that `a` is the chain of ancestors of `x` from the root; it is unique (`chain_unique`). `IsSched parent S`: no vertex is scheduled twice, every entry carries the chain of its vertex, every vertex is scheduled, and a vertex comes before each of its ancestors. The bag of a position is its chain then its vertex (`bagp`); its *tree* is the set of positions whose bag extends its bag (`tree`); its *children* are the earlier positions whose chain is its bag (`kids`); the arcs introduced at a position join its vertex to its ancestors (`arcsAt`), and the arcs of its tree are those introduced in it (`arcsTree`). On a schedule the trees of two children are disjoint (`tree_kids_disjoint`) and their arcs are apart with respect to the parent's bag (`apart_arcsTree_kids`); the arcs of a tree are the arcs introduced at the position or in the tree of a child (`arcsTree_eq`).
* **The folds.** A fold of joins over the forgotten tables of the children, each correct for its relation on the parent's bag extended by the child, is correct for the union of the relations (`joinFold_correct`). A fold of arc steps introducing the arcs between a vertex and its ancestors (`arcsTo`) is correct for the arcs it introduces (`arcsFold_correct`); the vertex has no arc of the children's relations to an ancestor.
* **The invariant along the schedule.** The table at a position is the node table of its vertex with the tables of its children (`store_nth`). By induction on the position, the table at every position is correct for the arcs of its tree on its bag (`store_correct`).
* **The value.** `maxSel cov` is the greatest size of a selection realized for `cov`. Every realized selection is at most the programme (`cardRel_le_run`): its pieces along the trees of the roots are realized for the arcs of their trees (`cardRel_split_roots`; every arc of the relation is introduced in the tree of a root, `arcsTree_cov`), and the table of each root covers its piece. The programme is at most `maxSel cov` (`run_le_maxSel`): the selections attaining the maxima of the roots' tables are united and each vertex is labeled by the labeling of its own tree, which is well defined since the trees of distinct roots are disjoint (`tree_roots_disjoint`), and the union is realized because every arc of the relation lies in a single tree. Both need that the relation is asymmetric and that the two ends of every arc are ancestor and descendant; the second also needs a labeling of all vertices that is strictly increasing on every arc. So `run U cov v0 S = maxSel cov` (`run_eq_maxSel`).
* **The covers of a strict order.** The covers are asymmetric (`coversB_asym`) and the positions in a linear extension label them strictly (`coversB_labelable`); the greatest size of a selection realized for the covers is the greatest number of bumps (`maxSel_coversB`, by `exists_feasible_of_maxBumps` and `cardRel_le_maxBumps` of [Selection.lean](../MathProofs/HasseJump/Selection.lean)). Hence **`run_eq_maxBumps`**: for a finite strict order `lt` and a schedule in which the two ends of every cover of `lt` are ancestor and descendant, `run allStates (coversB lt) v0 S = maxBumps (R := lt) univ`.

The audit restates `store_correct`, `run_eq_maxSel` and `run_eq_maxBumps`, and proves the hypotheses of the last on its six small schedules, on `Fin 3` and `Fin 4`: each schedule is an `IsSched` of a forest in which the ends of every cover are ancestor and descendant, and the covers of the six orders are the relations of arcs of the audit's computable check. So the values the programme computes there (2, 0, 1, 1, 2, 3) are the greatest numbers of bumps of the three-chain, the antichain, the V, the three-star, the diamond and the four-chain.

**Not proved in tranche 3:** the items that tranche 4 below takes up, and the rest of its list.

## The number of states and the running time (tranche 4)

Four modules under [lean/MathProofs/HasseJump/](../MathProofs/HasseJump/), all in `HasseJump`, importing nothing outside the family and the cost model of [HasseTreedepth](hasse-treedepth.md). They add no law to the cost model.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `Bound` | 218 | 38 | 31 | `length_allCodes_le`, `length_allStates`, `length_allStates_le`, `length_store_le` |
| `Cost` | 656 | 102 | 87 | a code for `State`; every step of the programme in polynomial time on inputs whose tables are good (`pts_init`, `pts_join`, `pts_arcStep`, `pts_arcsFold`, `pts_joinsFold`, `pts_nodeTab`, `pts_storeStep`); `runs_foldl_bound` |
| `Coded` | 433 | 56 | 45 | the programme on numbers (`runIn`), valid coded inputs (`ValidIn`); `runIn_eq_maxBumps`, `pts_runIn`, `csize_univ`, `runIn_time`, `fpt_runIn` |
| `Universe` | 440 | 84 | 69 | `vecs`, `allStates` and the universes computed on padded inputs (`pts_vecsP`, `pts_statesP`, `pts_univP`); `runs_powF`; `runSched`, `runSched_eq_maxBumps`, `runSched_time`, `fpt_runSched` |

* **The number of states** ([Bound.lean](../MathProofs/HasseJump/Bound.lean)). The self-consistent codes on `b` positions are at most `b^b` (`length_allCodes_le`), the states are the codes times `4^b` (`length_allStates`), so `(allStates b).length ≤ b^b * 4^b` (`length_allStates_le`). Every table of the programme on a schedule whose chains have at most `d` ancestors has at most `(d+1)^(d+1) * 4^(d+1)` entries (`length_store_le`): no step creates two entries of one state.
* **The steps in a cost model** ([Cost.lean](../MathProofs/HasseJump/Cost.lean)). States are coded as triples of lists. The values in a table grow along the folds, so a fold's time is bounded along its actual accumulators (`runs_foldl_bound`, with an explicit time; `pts_foldl_gen` follows from it) and not by an inductive invariant. Tables are *good* for a universe (`TabGood`): their states lie in the universe and their values are at most a given bound; the steps keep good tables good, and on good tables each step runs in polynomial time in every cost model.
* **Coded inputs** ([Coded.lean](../MathProofs/HasseJump/Coded.lean)). `runIn` runs the programme on a triple `(universes, rows, schedule)`: the universe of a bag of `b` positions is the `b`-th list, the arcs are read from the rows (`entry`), and vertices are numbers. A coded input is *valid* (`ValidIn`) when its schedule is a schedule (`IsSched`) of a forest on `Fin n` read as numbers, the relation of its rows is asymmetric on `Fin n`, the universes are `allStates b` for `b` below their number, and every bag has fewer positions than that number. On valid inputs every table has values at most the length of the schedule (`storeIn_values_le`), the programme is the greatest number of bumps when the rows are the covers of a strict order and the ends of every cover are ancestor and descendant (`runIn_eq_maxBumps`), and it runs in polynomial time in the size of the whole input (`pts_runIn`). The universes of all bags of fewer than `D` positions have size at most `univBound D = D (D^D 4^D ((D+4)^2+1) + 1) + D + 1` (`csize_univ`), so on valid inputs the time is at most `C (univBound D + 2)^e (s + 1)^e`, with `D` the number of universes and `s` the size of the rows and the schedule (`runIn_time`); `fpt_runIn` states this as `FPTComputable` with the number of universes as parameter.
* **The universes computed** ([Universe.lean](../MathProofs/HasseJump/Universe.lean)). Powers by repeated multiplication run within an explicit polynomial of `m^k + m + k` (`runs_powF`). On inputs padded by `N ≥ Q b = (b+4)^(2b+4)`, `vecs`, `allStates b` and the universes of all bags of fewer than `b` positions run in polynomial time (`pts_vecsP`, `pts_statesP`, `pts_univP`). `runSched` takes a valid input without universes (`ValidS`: rows of an asymmetric relation and a schedule of a forest on `Fin n`, read as numbers), computes `d = depth`, the largest number of ancestors in the schedule, computes the padding `(d+6)^(2d+8)` and the universes of bags of fewer than `d+2` positions, and runs `runIn`. It is the greatest number of bumps on a schedule of the covers of a strict order (`runSched_eq_maxBumps`), and **in every cost model it runs in at most `C ((Q (d+2) + 1)(s + 1))^E` steps, `Q (d+2) = (d+6)^(2d+8)`** (`runSched_time`), that is `2^{O(d log d)} · poly(s)`; `fpt_runSched` states it as `FPTComputable` with the depth of the schedule as parameter.

The audit restates these theorems with the definitions written out (`Q`, `univBound`, `depth`, `univOf`, `runIn`, `runSched`, `ValidS`, `schedProblem`) and proves an instance of `runSched_eq_maxBumps` on the coded four-chain (its cover rows and its schedule as numbers), whose value it evaluates to 3; it evaluates `allStates 3` to 832 states, below `3^3 4^3 = 1728`.

**Scope of the time bound.** The parameter is the depth of the elimination-forest schedule given with the input, not the treewidth of the Hasse diagram: the note's `2^{O(t log t)} poly(n)` in the treewidth `t` is not proved, and since treedepth can exceed treewidth by a factor `log n`, the depth bound does not imply it. The schedule and the rows of the covers are part of the input; neither the elimination forest nor the covers are computed from the order in this time bound.

**Still open at tranche 4** were the weighted implementation, the running time in the treewidth (from a tree decomposition of the Hasse diagram), and computing an elimination forest or the covers inside the time bound.

## Decompositions and schedules (tranche 5)

[Treewidth.lean](../MathProofs/HasseJump/Treewidth.lean) uses a finite forest of bags. A vertex occurs on every path from one of its occurrences up to its highest bag. Ancestor bags give `treewidthLE_of_treedepth`. Pulling bags back along the projection from two copies gives `doubleBags` and `tw_liftCode`.

The homes above any vertex form a chain. Break ties by vertex index, then choose the strict ancestor with the largest ancestor set as parent (`forest_of_order`, `forest_of_decomposition`). The union of bags on a root path bounds the chain size (`home_path_bound`). Sorting by decreasing depth gives `schedule_of_decomposition`. For nonempty orders with supplied cover rows, `run_of_decomposition` combines this existence result with exactness and the execution bound, using `d ≤ h(t+1) - 1` for decomposition height `h` and width bound `t`.

## Scope of the family

The umbrella imports the project modules under `HasseJump` and their HasseTreedepth and URMTreewidth dependencies. [HasseJumpAudit](../HasseJumpAudit.lean) checks every imported project declaration, including private helpers. See the [verification record](../../VERIFY-196.md#tranche-84-checks) for the current scope and separate companion pin.

## Path blocks and weights (tranche 6)

For a subset of covers, `path_block` in `MathProofs.HasseJump.Contraction` characterizes simultaneous realization by the degree bounds and acyclicity of the contracted digraph. The blocks include isolated vertices. `feasible_iff_realized` permits extra bumps, and `labels_iff_rat` relates natural and rational levels. For natural weights, `weighted_optimum` gives an extension whose bump set maximizes both objectives. At tranche 6 the programme and its cost bound concerned the unweighted value.

## From the order matrix (tranche 7)

[Preprocess.lean](../MathProofs/HasseJump/Preprocess.lean) uses the shared cover test from Codes. Two maps compute all entries (`pts_coverRows`, `entry_coverRows`). The input `OrderIn` promises a valid schedule with comparable ends for each cover. Its proof is erased. `pts_prepareOrder` constructs the input for `runSched`. The theorem `runOrder_correct` includes the empty order.

For n vertices, `csize_schedule` bounds the schedule by 4(n+1)³ and `csize_orderIn` bounds the whole input by 12(n+1)³. The bound `runOrder_time` is `C ((Q(d+2)+1)(n+1))^E`, where d counts strict ancestors at a deepest vertex. Thus `fpt_runOrder` uses vertex count as size. The theorem `runOrder_of_decomposition` substitutes the depth bound max(h(t+1)−1,0) for some schedule. It does not pay for finding a decomposition, forest or schedule.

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

## Width certificates and weighted bag transfer (tranche 12)

[Frontier](../MathProofs/HasseJump/Frontier.lean) checks a Boolean ancestor matrix. The bag of x retains x and the ancestors adjacent to its subtree. `sound` realizes an accepted matrix as a decomposition, and `complete` converts any width witness into an accepted matrix. `search_some` and `search_none` verify exhaustive search given a complete listing. `separator` gives child boundary containment. `restrict_correct` and `extend_correct` transport weighted tables across an ordered intersection. `absorb_correct` and `absorb_length` prove the local join and its output bound. The full scheduled run still uses ancestor chains.

## Parent search and coded verification (tranche 13)

[ParentSearch](../MathProofs/HasseJump/ParentSearch.lean) replaces independent matrix bits with one optional parent per listed vertex. The candidate list has length (n+1)^n. Theorems `closure_iff`, `parentSearch_some` and `parentSearch_none` connect the reachability scan and the search to treewidth.

[WidthCheck](../MathProofs/HasseJump/WidthCheck.lean) proves `exists_checkWidth` and `exists_checkParentsWidth` on coded graphs. The corresponding `pts_checkWidth` and `pts_checkParentsWidth` bound one verification in every cost model, including closure for the latter. Acceptance concerns the decoded relation. The checker permits redundant entries and self pointers. Neither enumeration has the target width dependence.

In Frontier, `top_connected` finds a vertex above every member of a nonempty connected set. Theorem `balanced_bag` uses this to prove that a smallest subtree holding more than half the marks supplies a balanced separator. The empty separator suffices if no subtree is heavy.

## Binary schedules and recovery (tranche 14)

[Split](../MathProofs/HasseJump/Split.lean) groups components into two sides with a three-quarter terminal bound. Theorem `plan_exists` uses at most |D ∖ B| forks for region D with required interface B. It bounds bag size by 5(t+1)+1. The separate routing list at a fork records its left region.

`Schedule.eval` routes arcs to leaves, introduces them using weighted arc steps and absorbs child tables at each fork. The induction in `compile_plan` proves the endpoint conditions. Theorems `width_optimal` and `width_recovery` give one schedule valid for every weight function, including on the empty order. The latter returns a vertex list by score refinement and realization. Schedule existence uses a width witness. Efficient construction and the binary runtime on these schedules remain open.

## Constructing binary schedules (tranche 15)

[Construct](../MathProofs/HasseJump/Construct.lean) implements `Frontier.construct xs G t`. The graph, vertex listing and width bound determine the schedule. Given a complete listing without duplicates and Hasse treewidth at most t, `construct_recovery` proves optimality of the vertex list returned by `recover` with this schedule for all nonnegative integer weights.

For k = t+1, `marks_spec` pads each interface to 4k+1 marks at a fork. The search tries k-element separator sets and subsets of the marks. Flooding from the marked subset recovers enough components to preserve both mark counts (`side_spec`, `chooseCut_good`). The shared `split_bounds` and `fork_correct` lemmas give the fuel and table invariants in `build_spec`. The list length in `guesses_size` is choose(n,k) times 2^(4k+1) at a fork. A search with width-independent polynomial exponent and a coded runtime for these schedules remain open.

## Terminal cuts (tranche 16)

[Residual](../MathProofs/HasseJump/Residual.lean) represents capacities by arc multiplicity. In `grow_spec`, a search either finds a closed set avoiding the sinks or reverses a path. In the latter case every separating cut loses one unit of capacity. With fuel k+1, `cut_spec` finds a minimum cut whenever a cut of capacity at most k exists.

[Terminal](../MathProofs/HasseJump/Terminal.lean) gives `Frontier.terminalSchedule xs G t`. For k = t+1, each fork uses two disjoint sublists of 4k+1 marks, hence 3^(4k+1) patterns. The unit arc through a vertex pays for deleting it. Each adjacency has k+1 parallel arcs in each direction between outputs and inputs. The source and sink conditions bound surviving marks on each side (`terminalTrial_good`). The shared `buildWith_spec` yields `terminalSchedule_recovery` under the same promise as `construct_recovery`. The proof counts patterns and bounds network size. Coded running time remains open.

## From one cut to binary vertex recovery (tranches 17–20)

The cost proof for one fork starts with [PatternCost](../MathProofs/HasseJump/PatternCost.lean) and [MarkCost](../MathProofs/HasseJump/MarkCost.lean). They restore listing order and enumerate screened assignments. [TrialCost](../MathProofs/HasseJump/TrialCost.lean) checks the split, and [ResidualCost](../MathProofs/HasseJump/ResidualCost.lean) implements the cut with bounded folds. [ForkCost](../MathProofs/HasseJump/ForkCost.lean) supplies the unary padding and proves the single-search bound in every cost model.

For the binary solver start at [Transfer.run_correct](../MathProofs/HasseJump/Transfer.lean). The inputs are a coded poset, an upper bound on Hasse treewidth and binary weights. A proof that the bound holds is needed for correctness. The returned list contains the numerical indices of an optimal extension.

| Step | Lean result |
|---|---|
| Preserve the first successful trial under injective relabeling | [Transport.terminal](../MathProofs/HasseJump/Transport.lean) |
| Construct the same schedule on numerical indices, including left regions | [Transport.indexed_eq](../MathProofs/HasseJump/Indexed.lean) |
| Preserve all weighted rows, including order and multiplicity | [Transport.eval_map](../MathProofs/HasseJump/Indexed.lean) |
| Decode the binary recurrence and the maximum word | [Transfer.decode_table and value_top](../MathProofs/HasseJump/Transfer.lean) |
| Replace the routed predicates with actual matrices | [Transfer.routed_eq](../MathProofs/HasseJump/Routing.lean) |
| Cost matrix routing and one padded leaf | [Transfer.pts_route and pts_leaf](../MathProofs/HasseJump/Routing.lean) |
| Cost one padded child transfer and final vertex output | [Transfer.pts_transfer and pts_output](../MathProofs/HasseJump/Transfer.lean) |
| Compute a padded split, bag, child regions and interfaces | [Transport.pts_regions](../MathProofs/HasseJump/Regions.lean) |
| Bound retained rows, state sizes and word lengths | [Transfer.fits_routed and plan_size](../MathProofs/HasseJump/Storage.lean) |

The leaf and transfer steps require a unary bound at least Q(b) for bag size b. They charge the tables as part of the input. Tranche 21 bounds the retained tables and costs the child region update. Tranche 22 gives the written stack algorithm.

## Tranche 23 drafts

**UNVERIFIED.** The following entries describe the Lean source. The [verification record](../../VERIFY-196.md#tranche-23) lists the independent finite checks and the outstanding build.

### Recovery and automatic schedule selection

In `HasseJump.Frontier.Transfer.Traversal`, the input consists of a coded order, a unary guess `t` and raw binary weights. The subtype erases the proof of `accepts`. Any valid width bound supplies such a proof by `accepts_of_width`. The implementation interleaves terminal searches and evaluation. Search always uses the original cover matrix. Each visit also carries its routed matrix, and a join pops right before left and transfers left before right.

| File | Role in the proposed proof |
|---|---|
| [Construct](../MathProofs/HasseJump/Construct.lean) and [Terminal](../MathProofs/HasseJump/Terminal.lean) | `passes` checks the splits actually used. `buildWith_checked` and `terminalSchedule_checked` require only those checks. |
| [Traversal](../MathProofs/HasseJump/Traversal.lean) | `visit_spec` preserves arbitrary stack tails in 3f+1 steps for f forks. `execute` allows the remaining iterations to idle. |
| [StackStep](../MathProofs/HasseJump/StackStep.lean) | `pts_tick` charges one coded step even on malformed accumulators. It caps bag and restored interface lengths before exponential operations. |
| [StackInvariant](../MathProofs/HasseJump/StackInvariant.lean) | `simulate` relates every reachable step to the specification. The guards preserve scheduled bags, and at a fork the boundary is contained in the marked bag. |
| [StackSize](../MathProofs/HasseJump/StackSize.lean) | `prefix_size` charges both stacks, including pending masks, ordered lists, fuel, root bags and all retained binary tables. |
| [ForkCost](../MathProofs/HasseJump/ForkCost.lean) | `unpadPower` computes a unary power from a variable base and exponent. |
| [TraversalCost](../MathProofs/HasseJump/TraversalCost.lean) | `pts_drive` applies the bounded fold rule. `solve_eq` and `solve_correct` identify the output with the verified recursive solver. `solve_width_time` and `fpt_solve` concern the same function. |

For `b = 5(t+1)+1`, a single `u = Q(b+1)` covers both the guarded ternary search and all receiving bag universes. The target cost is `C ((u+1)(n+D+1))^E` for raw weight code size D. [ScheduleSearch](../MathProofs/HasseJump/ScheduleSearch.lean) checks increasing guesses starting at zero. The first success is bounded by the Hasse treewidth (`guess_spec`). Since smaller guesses can also work, this does not determine exact treewidth. `automatic_correct` takes just the order and weights and returns an optimal vertex list. `automatic_fits` bounds the resulting schedule. `selected_time` charges the final call to `solve` only. At tranche 23 the cost of guess testing and explicit decomposition output remained open.

### Signed counts and the ETH reduction

[SignedBags](../MathProofs/HasseJump/SignedBags.lean) links the distinct entries of `codeL` to shared classes of weak orders. `glue` applies `URMTreewidth.signedGlue_weakOrder` to two orders with matching bag codes. `insert_pins` keeps all levels of the second order visible. `forget_sign` detects loss of the last representative of a class using the actual projected state. A signed table invariant, implicit conditioned counts, ranking costs and clique-width extensions remain open.

[SixCycle](../MathProofs/HasseJump/SixCycle.lean) uses the loopless digraph and induced-DAG definitions from `URMTreewidth.Reduction`. The new lift has two private indices per arc. `chosen_dag` and `cycle_bound` give the upper estimate. `lower` assigns two private levels between endpoint ranks. `jumps_optimal` uses truncated subtraction at the empty graph. [SixCycleWidth](../MathProofs/HasseJump/SixCycleWidth.lean) originally attached one leaf per arc before doubling, targeting `max(2t+1,7)`. [Tranche 27](#tranche-27-drafts) uses the four smaller bags from the note. At tranche 23 the coded construction, its cost and the ETH implications remained open. [Tranche 25](#tranche-25-drafts) drafts the coded reduction and the conditional time transfer.

## Tranche 24 drafts

**UNVERIFIED.** These sources address G1 in `HasseJump.Frontier.Transfer.Traversal`. The [verification record](../../VERIFY-196.md#tranche-24) separates the seven finite replays from the pending Lean checks.

| File | Role in the proposed proof |
|---|---|
| [SeekCost](../MathProofs/HasseJump/SeekCost.lean) | `seek_fold` implements first success by retaining a successful accumulator. `seek_time` sums costs on actual accumulator and clock pairs. Only the cost allowance must be monotone. |
| [GuessCheck](../MathProofs/HasseJump/GuessCheck.lean) | `Probe.expand_eq` transports the numerical split test to the original vertex type. `Probe.visit` propagates the Boolean result through any pending tail, including a failed left child. `Probe.test_cover` identifies the bounded test with `accepts` for every guess on the coded cover matrix. |
| [GuessCost](../MathProofs/HasseJump/GuessCost.lean) | `Probe.pts_advance` caps the restored interface at 4k on arbitrary stacks. `Probe.prefix_size` bounds each reached stack. `Probe.pts_test` charges 2n+1 iterations on a padded input. `nextGuess_time` charges the power itself. `guess_time` combines all trials. |
| [AutomaticCost](../MathProofs/HasseJump/AutomaticCost.lean) | `recovery_poly` packages the order, successful guess and weights for `solve`. `automatic_time` and `fpt_automatic` apply to the function in `automatic_correct`. `pts_units` and `units_bumps` connect to `minimumJumps_correct`, `minimumJumps_time` and `fpt_minimumJumps`. |
| [JumpResult](../MathProofs/HasseJump/JumpResult.lean) | `scanBumps_eq` checks the numerical adjacency scan. `minimumJumps_size` bounds the list code by (n+1)². `pts_report` charges the final scan. `jumpResult_correct`, `jumpResult_time` and `jumpResult_bound` concern the same value and witness pair, including the empty order. |

The test and the final traversal share `pts_tail` in [StackStep](../MathProofs/HasseJump/StackStep.lean) and the generalized fold identity `fold_ticks` in [TraversalCost](../MathProofs/HasseJump/TraversalCost.lean). For a guess t put k = t+1. A failed trial has the same bound as a passing trial at that guess. At each step a successful split reduces the sum of the two child interior sizes by at least one relative to the parent. Charging each record twice its interior size plus one therefore covers both children and the step itself.

For Hasse treewidth w and raw weight code size D, put `u = Q(5(w+1)+2)`. The weighted time target is `C ((u+1)(n+D+1))^E`. The input consists of a coded order and binary weights. The unweighted function `jumpResult` takes the order alone and returns `(n - 1 - maxBumps, indices)` with truncated subtraction and a list from `minJumpExts`. Its bound drops D and uses `width_factor` to replace u+1 by `(w+2)^(73(w+1))`. None of these functions compute exact treewidth or return a decomposition.

[HasseJumpAudit](../HasseJumpAudit.lean) includes the proposed time statement, a tree-machine instance, axiom queries and examples for failed descendants, nonmonotone tests, the empty order and the final scan. These checks have yet to run.

## Tranche 25 drafts

**UNVERIFIED.** The [verification record](../../VERIFY-196.md#tranche-25) separates the Python replays and source scans from the pending Lean checks. The following declarations are under `HasseJump`.

### Supplied deletion sets

| File | Role in the proposed proof |
|---|---|
| [Relabel](../MathProofs/HasseJump/Relabel.lean) | `treewidthLE_comap` transports bags along an equivalence. `maxBumps_equiv` transports the objective. `jumpNumber` uses truncated subtraction, including on the empty order. |
| [CodedPairs](../MathProofs/HasseJump/CodedPairs.lean) | `minJumpExts_equiv` recovers a preimage of each optimal list. `jumpNumber_lift` and `knownPairs_lift` transfer the optimum and the immediate successor of every even index to the numerical order matrix. |
| [ModulatorReduction](../MathProofs/HasseJump/ModulatorReduction.lean) | `Modulator.query` supplies the lifted order, doubled deletion list and optimum. `query_count`, `query_param` and `query_size` give the original count, 2K and 2n. `pts_query` and `source_size` feed the time implication `extensions_of_minJump`. |

The source contains an order matrix and a list of K distinct indices leaving stars in the cover graph. The existence of centres is a promise. The target promises height at most two, an exact jump number, forced private pairs and a list leaving a forest with component diameters at most five. Both parameters measure the supplied list. The missing hardness theorem is for extension counting on this source, as in the interval-star route of #194.

### Conditioned counts of required subsets

| File | Role in the proposed proof |
|---|---|
| [PrefixRank](../MathProofs/HasseJump/PrefixRank.lean) | `rank_eq` identifies the computation from count queries with `decisionRank` on the filtered family. `read_rank` follows the distinguished member down each branch. `inverse` covers all valid indices for any separating tests. |
| [SignedDecisions](../MathProofs/HasseJump/SignedDecisions.lean) | `clipped_optimum` uses `score_le` and `score_trim` to find the maximum signed score. `mass_eq` applies source-batch cancellation to any original score and partial assignment. `count_eq` and `count_scheduled` identify optimum counts. `inverse` specializes to tests that include every cover. |

`PrefixRank.unrank` takes the counter, the remaining keys, the current decisions and the index. The output lists bits in key order. The counter receives decisions newest first. The signed reference counter ranges over all Boolean matrices. A negative bump in a realizing extension need not belong to its required subset. Efficient signed bag counts and the binary time bounds for these queries and decisions remain open.

### Six-cycle reduction

| File | Role in the proposed proof |
|---|---|
| [SixCycleCode](../MathProofs/HasseJump/SixCycleCode.lean) | `SixCycle.Instance.number_bijective`, `scan_iff` and `rel_target` identify the Boolean matrix constructed from an arbitrary ordering of the arcs with the lift in [SixCycle](../MathProofs/HasseJump/SixCycle.lean). |
| [SixCycleReduction](../MathProofs/HasseJump/SixCycleReduction.lean) | `Instance.reduce` returns an order of height at most two. `target_size`, `target_width`, `target_bumps`, `target_jump` and `decode_jump` give the parameter and objective statements on the actual code. |
| [SixCycleCost](../MathProofs/HasseJump/SixCycleCost.lean) | `pts_matrix`, `pts_reduce` and `pts_decode` charge both sides of one call. `input_size`, `output_size` and `answer_size` yield the overhead in `runs_feedback`, polynomial in the source vertex count. |
| [SixCycleTime](../MathProofs/HasseJump/SixCycleTime.lean) | `SmallFactor.peak` and `SmallFactor.affine` give the closure properties for `feedback_of_jump`. Its contrapositive `jump_lower` assumes the DFVS lower bound in the same model. |

The tranche 25 width bound was max(2w+1,7) for source width w. The current draft uses 2w+1. The proof takes a maximum over the entire allowed range, so no monotonicity of the time factor is required. `SmallFactor f` asks that every fixed power of f(w)+1 be bounded by a constant times (w+2)^(w+1). The [paper](../../preprints/hasse-jump-treewidth/paper.tex) gives the logarithmic interpretation and the application of the published ETH lower bound. The Lean implication starts with a bound on loopless digraphs measured by underlying treewidth. The formal derivation from ETH and the separate thin Hitting Set reduction remain open.

## Tranche 26 drafts

**PARTIAL and UNVERIFIED.** The new declarations are in `HasseJump.Clique`. [Tranche 26 checks](../../VERIFY-196.md#tranche-26) include finite comparisons and a static scan. The Lean audit is pending.

### Converting a supplied expression

| File | Role in the proposed proof |
|---|---|
| [CliqueTerm](../MathProofs/HasseJump/CliqueTerm.lean) | `Term.Presents` requires disjoint unions, distinct labels on links, coverage of every vertex and exact agreement on every ordered pair. `Term.edgeBit_iff` relates the Boolean interpreter to this semantics. `Context` carries final outside contacts and the label relation of later joins. |
| [CliqueProfile](../MathProofs/HasseJump/CliqueProfile.lean) | `profile` uses the absence of a three-cover shortcut. The existence of an outgoing cover beyond the cut determines both directed profiles within a base label. `Tracks` requires exactly the induced digraph on the current vertices. |
| [CliqueBatch](../MathProofs/HasseJump/CliqueBatch.lean) | `paints_spec` implements any idempotent name change by ordinary single-label recolourings. `links_spec` adds exactly the listed ordered rectangles. |
| [CliqueFork](../MathProofs/HasseJump/CliqueFork.lean) | `fork_ready` combines the two child invariants. At this point only same-side arcs have been added. Equal colours agree on all contacts across the cut and beyond the parent. |
| [CliqueJoin](../MathProofs/HasseJump/CliqueJoin.lean) | `Ready.cross` justifies a whole rectangle from one witness. `Ready.bit` justifies clearing an outgoing bit on all members of its colour. `Ready.finish` adds the rectangles, clears obsolete bits and merges palettes. |
| [CliqueOrient](../MathProofs/HasseJump/CliqueOrient.lean) | `directedTerm` compiles into a specified side. `orient_correct` specializes to the two Boolean tags on each of k names, proves the directed presentation and restores the original labels with both tags false. `convert_nodes` counts the instructions. |

The input supplies the order as well as an undirected expression for its Hasse graph. The output uses at most L(4k+1)² nodes for input length L. A unary link generates no output. Its effects are accounted for by the final cover tests when its endpoints first meet. No operation for a bulk relabelling or a parallel join is added to the language.

### Expression order on required subsets

| File | Role in the proposed proof |
|---|---|
| [CliquePorts](../MathProofs/HasseJump/CliquePorts.lean) | `Below.context` descends to any subterm. `port_unique` uses consecutive positions in a realizing extension. `dag_ports` applies to reachability orders, and `oriented_ports` bounds the ports per direction in an output subterm by 4k. |
| [CliqueAnnotation](../MathProofs/HasseJump/CliqueAnnotation.lean) | `read_cross` identifies a selected arc from its two exposed endpoints and the corresponding label pair. `questions_agree` reconstructs both internal arcs and remaining ports by induction. `questions_separate` gives separation on any family of feasible selections. |
| [CliqueShape](../MathProofs/HasseJump/CliqueShape.lean) | `convert_cuts` proves equality after erasing unary nodes and colour names. `questions_slots` counts two bits per vertex and two square matrices per union. `orient_length` bounds the number of questions by L(32k²+2) using the original length. |
| [CliqueIndex](../MathProofs/HasseJump/CliqueIndex.lean) | `annotationCount_eq` identifies the signed sum at the original optimum with the size of the conditioned family. `annotation_inverse` applies `PrefixRank.inverse` to the expression questions. |

The directed relation may contain extra comparisons provided it contains the covers and lies in the order. Keys are read in postorder with the incoming bit before the outgoing bit, then the left-to-right matrix before the reverse matrix at each union. Within a matrix the source label is the outer loop. The counter still sums over Boolean matrices. The conversion has no formal cost proof. The expression finder, MSO automaton, extrema algorithm, efficient signed evaluation and the running times of the indexing algorithms remain open.

## Tranche 27 drafts

**PARTIAL and UNVERIFIED.** The [verification record](../../VERIFY-196.md#tranche-27) distinguishes the failed bakkie build of tranche 25 from the pending check of the current head. All statements below describe the intended proofs.

### The six-cycle objective and witnesses

| Module | Role |
|---|---|
| [SixCycle](../MathProofs/HasseJump/SixCycle.lean) | `viaArc` decides one arc's comparisons before `cross` searches the arc subtype. `cycle_bound` counts positions of the filtered six-edge list. `upper_chosen` retains the actual number of selected original diagonals. `lift_induced` keeps the extension and all required diagonals from the rank construction. |
| [SixCycleWitness](../MathProofs/HasseJump/SixCycleWitness.lean) | `kept` reads consecutive original pairs. `project_extension` proves acyclicity and bounds the bumps. `deletion_error` bounds the additive error in the complement. `optimal_image` identifies the image of all optimal extensions with all maximum induced DAGs. |
| [SixCycleDecode](../MathProofs/HasseJump/SixCycleDecode.lean) | `deletions` filters the first n indices by the two positions in a numerical list. `valid_deletions` gives valid indices with no repetitions. `Instance.read_kept` transports the projection through the numbering. `Instance.recover` gives the residual DAG and exact deletion count. |

### Width and running time

| Module | Role |
|---|---|
| [TriangleBags](../MathProofs/HasseJump/TriangleBags.lean) | `extend_width` adds a finite family of fresh vertices along old edges. Each receives a leaf bag with its two endpoints. The width hypothesis is per new vertex, allowing the empty family at any width. |
| [SixCycleWidth](../MathProofs/HasseJump/SixCycleWidth.lean) | `width` applies this step four times after doubling the original bags. A source arc forces t ≥ 1. The bound 2t+1 holds also at t = 0 and transfers to the coded order by [Instance.target_width](../MathProofs/HasseJump/SixCycleReduction.lean). |
| [SixCycleCost](../MathProofs/HasseJump/SixCycleCost.lean) | `runs_decoded` combines input preparation, one call and a polynomial decoder for results of bounded code size. `runs_feedback` specializes this to the jump number. |
| [SixCycleOrder](../MathProofs/HasseJump/SixCycleOrder.lean) | `ReturnsOptimal` allows any choice among optimal lists. `extract_correct` proves the output specification. `pts_deletions` charges two searches per vertex using `Certificate.pts_idx`. `runs_extract` returns the set as a list and `runs_feedback_of_order` returns its size. |
| [SixCycleTime](../MathProofs/HasseJump/SixCycleTime.lean) | `peak` maximizes over widths through 2t+1. The power test uses the fourth power at the source width. `jump_lower` and `order_lower` share the same overhead and parameter proof. |
| [SixCycleExponent](../MathProofs/HasseJump/SixCycleExponent.lean) | `SmallExponent e` requires every fixed multiple of e(w) to be eventually bounded by (w+1) floor(log₂(w+2)). `fast_iff_binary` proves the equivalence of the two time classes. `binary_lower` states the two conclusions under the same source assumption. |

The identification with real little-o notation and the implication from ETH to the source lower bound remain written arguments. The projection is onto and can have several extensions over one deletion set. It supplies no counting identity.

## Tranche 28 drafts

**PARTIAL and UNVERIFIED.** [Tranche 28 checks](../../VERIFY-196.md#tranche-28) cover finite examples and static source checks. The following statements describe the proposed proofs.

### Thin Hitting Set

Each of m sets specifies at most one column in each of q rows. The input is a table of optional columns. `Thin.Hits` asks for a function from rows to columns that agrees with some present entry in every set.

| Module | Role |
|---|---|
| [ThinGraph](../MathProofs/HasseJump/ThinGraph.lean) | `step` encodes each candidate cell by a four-arc path through its row between consecutive marks. Opposite arcs enforce incompatibilities, including between the two witnesses of an absent cell. `slot_inj` and `full` bound an induced DAG by H = 2q+1+2m and recover both witnesses of one present cell per set at equality. |
| [ThinDecision](../MathProofs/HasseJump/ThinDecision.lean) | `dag_of_hits` places each chosen row between consecutive marks. `read_gaps` gives uniqueness of the column. `assign` reads the first surviving pair per row and defaults to the row index. `hits_iff_max` and `hits_iff_bumps` characterize equality. For n vertices and a arcs in the source digraph, `hits_iff_jumps` tests J+1+H = 2n+2a. `hits_iff_assignment` checks the word decoded from any optimal list. |
| [Intervals](../MathProofs/HasseJump/Intervals.lean) | A vertex has a closed integer interval and a reusable label. Adjacent vertices overlap, and overlapping vertices have distinct labels. `Intervals.path` uses the integer times through the last start as a chain of bags. |
| [SixCycleIntervals](../MathProofs/HasseJump/SixCycleIntervals.lean) | `stamp_inj` puts each arc at its own time in the first common block of its endpoints. `layout_hasse` uses the two copies of each source label and four labels shared among all arc gadgets. |
| [ThinPath](../MathProofs/HasseJump/ThinPath.lean) | The core persists at all times and local witnesses of one set share a single time. `source_path`, `target_tree` and `target_path` give bounds of 4q, 8q+1 and 8q+5 respectively. The tree uses the earlier triangle bags. |

### Supplied linear expressions

| Module | Role |
|---|---|
| [LinearPins](../MathProofs/HasseJump/LinearPins.lean) | `Clique.Linear` permits only a singleton on the right of each union. `Sweep.introduce_pins` preserves singleton colours on all intervals still present. Previous owners of a reused colour move to one dead colour. `symmetric_read` describes the undirected reading. |
| [LinearLinks](../MathProofs/HasseJump/LinearLinks.lean) | `contacts_ne` gives distinct labels on each link. `linked` identifies exactly the new arcs after expansion of the rectangles. |
| [LinearSweep](../MathProofs/HasseJump/LinearSweep.lean) | `compile_correct` maintains the induced digraph on the processed vertices. `emit_spec` includes sorting an arbitrary vertex enumeration and bounds the emitted length by (N+1)². |
| [ThinExpression](../MathProofs/HasseJump/ThinExpression.lean) | `expression_spec` accepts any injective arc numbering and duplicate-free vertex enumeration. `reduction` takes both from finite types and combines the objective, height, width and expression statements. `card_palette` counts 8q+7 labels including the dead colour. |
| [ThinBounds](../MathProofs/HasseJump/ThinBounds.lean) | `vertex_bound` and `query_bound` give N+1 ≤ 7s⁴ and N+L+1 ≤ 98s⁸ for s = q+m+1. `factor_bound` applies the previous maximum operation three times. `one_call` assumes polynomial overhead and charges a call to a solver with a small factor, allowing any parameter through 8q+7. |

The paper uses the thin Hitting Set source lower bound in [Bonamy et al., §6, Theorem 16](https://arxiv.org/pdf/1707.01470). The direct construction keeps the separator marks of Lemma 17 and enforces intervals with the witness pairs above. Formal machine costs for encoding the source, preparing and reading this query, and the derivation of source hardness from ETH remain open. The reduction supplies an expression for the constructed graph. It gives no algorithm to find one for an arbitrary graph.

## Tranche 29 drafts

**PARTIAL and UNVERIFIED.** The entries below describe the proposed proofs in `HasseJump.Sheets`. See the [checks and handoff](../../VERIFY-196.md#tranche-29-checks). All these files enter the umbrella through [RankMagnitude](../MathProofs/HasseJump/RankMagnitude.lean).

### Cancellation and attachment

| Module | Role |
|---|---|
| [RankSheet](../MathProofs/HasseJump/RankSheet.lean) | `compress_eq` identifies each dense restriction by its pairwise comparisons. `gluing` rewrites the two restrictions in the language of the existing weak-order lemma. |
| [RankIntegral](../MathProofs/HasseJump/RankIntegral.lean) | `integral` charges a minus sign for each level. `integrate_union` sums a statistic determined by two restrictions with one correction for each common level. |
| [RankPeel](../MathProofs/HasseJump/RankPeel.lean) | `pin` uses one least successor of a source block when it has any. `peel` sums over all insertions of that block, with total factor −1. |
| [RankBlocks](../MathProofs/HasseJump/RankBlocks.lean) | `block_integral` inducts on the vertex set by deleting one whole source class. `respects_iff` translates to equality on selected edges and strict increase on the others. |
| [RankIndicator](../MathProofs/HasseJump/RankIndicator.lean) | `blocks_add_arcs` counts one sink per path. `statistics` gives the sum of any integer statistic over feasible required subsets. A retained order with r levels and j tied covers contributes sign (−1)^(n+r+j). |
| [RankSlots](../MathProofs/HasseJump/RankSlots.lean) | `legal_union` separates monotonicity, decisions and degree tests across disjoint edge sets. `score_add` adds tied-edge counts and original scores. |
| [RankTable](../MathProofs/HasseJump/RankTable.lean) | `model` acts on any test of state and score. `attach_model` projects both codes onto the intersection in parent order, checks slots and transfers the signed product. The parent keeps its bag and code. |

### Two row sets for the same schedule

| Module | Role |
|---|---|
| [RankCache](../MathProofs/HasseJump/RankCache.lean) | `read_model` recovers the measure from rows on a score window satisfying `Spans`. `sizes_span` bounds unit scores by n. `window_span` allows all integer weights but can give a very large window. |
| [RankPeak](../MathProofs/HasseJump/RankPeak.lean) | `Match` requires agreement of the two tests up to every attainable clipped score at the given state, with vanishing below that score. `prune_peak` preserves equality of the tested sums using targets supplied by the numerical table. |
| [RankPeakJoin](../MathProofs/HasseJump/RankPeakJoin.lean) | `transfer_test` glues numerical witnesses at compatible states. Strict domination on either side forces the parent test to vanish. `attach_peak` transports the invariant over both inputs. |
| [RankSchedule](../MathProofs/HasseJump/RankSchedule.lean) | `Sound` combines the full and pruned invariants with numerical correctness. A fork starts with the edgeless bag and attaches the two routed children. At bag size b, `rows_bound` gives b^b 4^b times the window size and `optimal_bound` gives b^b 4^b regardless of weights. |
| [RankAutomatic](../MathProofs/HasseJump/RankAutomatic.lean) | `selected_sound` applies to the first accepted terminal schedule for every rule and score window satisfying the hypothesis. `selected_size` gives at most n forks and bags of size at most 5(t+1)+1 for actual Hasse treewidth t. |
| [RankQueries](../MathProofs/HasseJump/RankQueries.lean) | `query_eq` identifies the full result with `SignedDecisions.mass`. `histogram` specializes to cardinalities. `optimumMass_eq` recovers the unrestricted optimum level using only pruned tables. `counter_eq` and `indices` count winners under a prefix and recover their bit vectors at zero-based indices. |
| [RankMagnitude](../MathProofs/HasseJump/RankMagnitude.lean) | `single_eval` gives one score per reachable numerical state. `optimal_entry` identifies each stored signed value with its full coefficient, of magnitude at most (a+1)^a for a processed vertices. |

The numerical targets ignore decisions and clip negative weights. The signed coefficients use the actual weights and decisions. A zero coefficient keeps its row. Off-cover true decisions give zero at the root and repeated inconsistent bits cannot pass. The target stays fixed for every prefix. These indices refer to required subsets, which may allow extra bumps in an extension.

The definitions use finite types and classical predicates. There is no coded signed evaluator, proof of transient arithmetic costs or machine bound for prefix queries and indexing yet.

## Tranche 30 drafts

**PARTIAL and UNVERIFIED.** The new namespace is `HasseJump.Extrema`. The [audit](../HasseJumpAudit.lean) imports all 14 modules through [ExtremaBounds](../MathProofs/HasseJump/ExtremaBounds.lean). See the [finite checks and handoff](../../VERIFY-196.md#tranche-30-checks).

### What an expression table stores

A horizontal cover is forced into the required subset. At each occupied colour retain the minimum and maximum ranks in the joint weak order of all tokens. The minimum is available when one vertex attains it and that vertex has no incoming horizontal arc. The maximum uses the outgoing direction. The two flags are independent. A row of degree j receives sign (−1)^(r+j) for each admissible order on the current vertices with r levels and j horizontal arcs.

| Module | Role |
|---|---|
| [ExtremaCaps](../MathProofs/HasseJump/ExtremaCaps.lean) | `best_group` characterizes all attaining vertices after coalescence. By `ready_group` an available extreme requires one winning group with its own extreme available. |
| [ExtremaView](../MathProofs/HasseJump/ExtremaView.lean) | `view_order` and `view_slot` specify the normalized rank and availability functions. `view_eq` makes the normalization independent of rank gaps. |
| [ExtremaPaint](../MathProofs/HasseJump/ExtremaPaint.lean) | `paint_view` takes extrema over the old tokens mapping to a new token. It handles arbitrary colour maps including merging the two child palettes. |
| [ExtremaLink](../MathProofs/HasseJump/ExtremaLink.lean) | `strict_fill`, `clear_of_fill` and `clear_fill` test a previously absent rectangle. An equality at its two extremes adds one arc. `close_view` clears just the two affected directions. |
| [ExtremaTable](../MathProofs/HasseJump/ExtremaTable.lean) | `entry` includes the sign of the selected arcs. `total` adds the sign of the levels. `connect_total` and `paint_total` act on arbitrary tests of state and degree. |
| [ExtremaCache](../MathProofs/HasseJump/ExtremaCache.lean) | `read_total` tabulates the measure with every degree from zero through n, including zero values. `magnitude` bounds each coefficient by (d+1)^d on d processed vertices. |

### Signed union

| Module | Role |
|---|---|
| [ExtremaGlue](../MathProofs/HasseJump/ExtremaGlue.lean) | `bridge` glues the visible vertices first to one child and then to the other. `named_bridge` allows several tokens to name one actual vertex. Child agreement forces the corresponding ties. |
| [ExtremaWeave](../MathProofs/HasseJump/ExtremaWeave.lean) | `weave_integral` chooses witnesses separately for each pair of full child orders. The transition enumerates only joint token orders. For a and b distinct child levels on tokens, and m on the joint tokens, the correction is (−1)^(a+b+m). |
| [ExtremaSides](../MathProofs/HasseJump/ExtremaSides.lean) | `good_union` separates the degree and monotonicity checks. `fuse_view` combines the availability bits on disjoint palettes and records the merged order. |
| [ExtremaFork](../MathProofs/HasseJump/ExtremaFork.lean) | `fork_total` replaces the signed integral over a disjoint union by two table reads and a sum over compatible orders. |

### From syntax to answers

| Module | Role |
|---|---|
| [ExtremaShadow](../MathProofs/HasseJump/ExtremaShadow.lean) | `active` excludes every pair supplied by a higher link. `active_paint` pulls the exclusion back through a colour map. `shadow_fresh`, `shadow_fill` and `shadow_skip` allow repeated links, including partial overlap after recolouring. `active_fork` gives the disjoint union of active child arcs. |
| [ExtremaRun](../MathProofs/HasseJump/ExtremaRun.lean) | `build_total` and `table_total` induct on the actual expression with arbitrary future links and requested palette. Only empty and singleton terms use the defining integral directly. `table_length` bounds the stored rows by M = (n+1)(2k+1)^(2k) 2^(2k). |
| [ExtremaAnswer](../MathProofs/HasseJump/ExtremaAnswer.lean) | `histogram_eq` uses `Sheets.statistics` at the root, with a separate empty-order case. `best_eq` reads the last positive degree and `jump_eq` returns the jump number. `undirected` applies the directed results to the 4k-colour conversion. |
| [ExtremaBounds](../MathProofs/HasseJump/ExtremaBounds.lean) | `merged_pins` allows up to 4k tokens before coalescence. `candidate_bound` gives at most M³(4k+1)^(4k) combinations for a scan over parent rows, both child rows and merged orders. `product_bound` bounds each product of two stored coefficients. |

These are noncomputable finite definitions. The quantitative argument takes an expression of the **actual covers**. A shortcut in a general DAG could invalidate the degree test on an otherwise feasible path. The more general [annotation theorem](#tranche-26-drafts) still uses an exhaustive counter. The algorithm here addresses the unweighted histogram and jump value. It does not return a vertex list, index annotated subsets or find an expression. Binary implementation and machine costs remain open.

## Tranche 31 drafts

**PARTIAL and UNVERIFIED.** The [audit](../HasseJumpAudit.lean) imports the following 17 modules through [SlotWitness](../MathProofs/HasseJump/SlotWitness.lean). The [verification record](../../VERIFY-196.md#tranche-31) separates the finite checks from the pending coordinator build.

### From a directed presentation to exact covers

The namespace is `HasseJump.Clique.Dag`. A strict comparison uses a nonempty path in the full graph. A cut may omit some intermediate vertices of that path.

| Module | Draft result |
|---|---|
| [DagReach](../MathProofs/HasseJump/DagReach.lean) | `path_iff` requires one actual arc followed by a backwards flood allowing waits. It detects nonempty closed walks. `strict` uses acyclicity. |
| [DagProfile](../MathProofs/HasseJump/DagProfile.lean) | `outside` copies paths and preserves the existence of an intermediate vertex in both directions. The key consists of a base colour and the sets of colours on strict successors and predecessors inside the cut. |
| [DagBanks](../MathProofs/HasseJump/DagBanks.lean) | `route_spec` stages new names in a spare bank before moving to the destination. `used_length` bounds a scan by both the listing length and palette size. [CliqueBatch](../MathProofs/HasseJump/CliqueBatch.lean) now exposes `Term.paint_scan` for these partial scans. |
| [DagStable](../MathProofs/HasseJump/DagStable.lean) | `stable` shows that no child class splits when computing a parent key. `label_card` gives $p=3k4^k$ names. |
| [DagJoin](../MathProofs/HasseJump/DagJoin.lean) | `split_fork` separates child banks. `Split.cross` justifies a full directed rectangle for every cross cover. `Split.join` finishes the induced graph before routing the names. |
| [DagCompile](../MathProofs/HasseJump/DagCompile.lean) | `assemble_spec` uses the final induced covers throughout. `reduce_correct` gives the directed and symmetric readings. `assemble_cuts` and `assemble_linear` preserve the cut tree and linearity. |
| [DagAnswer](../MathProofs/HasseJump/DagAnswer.lean) | `fromTerm_correct` and `fromTerm_size` take only syntax and a listing. For a permutation of n vertices the length bound is $L(1+\min(n,p))^2$. `answers` and `coded` apply the signed recurrence at the root. |

### Indexing required subsets with ordinary histograms

The namespace is `HasseJump.Clique.Slots`. In vertex order, ask for an incoming slot and then an outgoing slot. A bit is set precisely when a **required** arc uses it. The caller can select any cardinality j, including the maximum. Each valid index denotes one subset.

| Module | Draft result |
|---|---|
| [SlotIndex](../MathProofs/HasseJump/SlotIndex.lean) | `decode_eq` and `recover_eq` use at most n rounds of reserving columns of singleton rows. `inverse` also applies to integer-weight winners via the older exhaustive counter. |
| [SlotLeaves](../MathProofs/HasseJump/SlotLeaves.lean) | `feasible_attach`, `representation` and `card_attach` separate the old selection from an injective choice of private leaves at free slots. |
| [SlotProduct](../MathProofs/HasseJump/SlotProduct.lean) | `product_value` groups enlarged selections by old arcs. A free slot with m leaves contributes $1+mz$. An occupied slot contributes 1. |
| [SlotGrid](../MathProofs/HasseJump/SlotGrid.lean) | `Grid.power` constructs rational weights for prescribed moments on distinct nodes by eliminating the last node. |
| [SlotExtract](../MathProofs/HasseJump/SlotExtract.lean) | `conditioned` extracts the maximum free count in the empty mask, zero free count in the occupied mask and size j from a family satisfying the displayed expansion. |
| [SlotCopies](../MathProofs/HasseJump/SlotCopies.lean) | `expansion_sample` supplies that expansion from the leaf product. `card_leafCopies_le` allows at most $4n^2$ added vertices on the grid. |
| [SlotStar](../MathProofs/HasseJump/SlotStar.lean) | `star_edges` checks the leaf replacement with one temporary and one retired colour. `star_nodes` charges four nodes per new vertex. |
| [SlotTerm](../MathProofs/HasseJump/SlotTerm.lean) | `decorate_correct` extends the replacement over the entire syntax. `decorate_nodes` gives a length bound of $L(1+4m)$ for m supplied leaf names. |
| [SlotTables](../MathProofs/HasseJump/SlotTables.lean) | `probe_value` uses [ExtremaAnswer](../MathProofs/HasseJump/ExtremaAnswer.lean)'s generalized `histogram_ranked`. `query_eq` identifies the result with the size-j prefix count. Inconsistent requests give zero. |
| [SlotWitness](../MathProofs/HasseJump/SlotWitness.lean) | `indices` inverts ranking and returns arcs. `listAt_correct` realizes a maximum set at any valid index. `nonempty_top` and `dag_witness` supply an optimal list from a directed DAG at index zero, even on the empty order. |

The reference families in the specifications range over Boolean matrices. The new size queries use decorated syntax and signed tables. For a DAG with shortcuts first use `Dag.fromTerm`. Applying the ranked histogram directly to the shortcut arcs would count a different family. The binary time estimate, including interpolation with shared values, remains written only. Finding an expression, the separate annotation automaton and fast arbitrary-weight expression queries remain open.

## Tranche 32 drafts

**PARTIAL and UNVERIFIED.** In `HasseJump.Clique.Slots.Machine`, the input is a `PosetCode` and a list of Booleans. Bit $2x$ records the incoming slot of vertex $x$, bit $2x+1$ its outgoing slot. The program reads absent bits as false and ignores surplus bits. It computes the covers itself.

| Module | Draft result |
|---|---|
| [SlotMachine](../MathProofs/HasseJump/SlotMachine.lean) | `prefix_length` and `prefix_size` bound the matrix after every prefix of passes. Each has $n^2$ cells and code size at most $3n^2+1$. `pts_run` and `pts_vertices` give polynomial time in the coded input size in every cost model. For at most $2n$ bits, `vertices_time` gives $C(n+1)^e$. |
| [SlotCorrect](../MathProofs/HasseJump/SlotCorrect.lean) | `relation_square` uses [Binary.product_cell](../MathProofs/HasseJump/VertexOrder.lean) to read cell $xn+y$. `relation_advance` identifies one simultaneous pass with `claimColumns`. `question_index` aligns the bit offsets. `run_eq` identifies the final matrix with [Slots.recover](../MathProofs/HasseJump/SlotIndex.lean) on every word. |
| [SlotCorrect](../MathProofs/HasseJump/SlotCorrect.lean) | `run_flags` recovers a feasible selection. `vertices_eq` identifies the numerical refinement and `realize_flags` gives an extension containing the selection. Extra bumps may occur below maximum cardinality. Infeasible words carry no realization or rejection guarantee. |
| [PrefixRank](../MathProofs/HasseJump/PrefixRank.lean) and [SlotCorrect](../MathProofs/HasseJump/SlotCorrect.lean) | `unrank_length` and `word_length` give exactly $2n$ bits, even for an out-of-range index. For a directed expression of the covers, `query_bound` gives at most $2^{2n}$ completions under any request, by injection into slot words. `run_index` agrees with [subsetAt](../MathProofs/HasseJump/SlotWitness.lean). `vertices_index` gives a minimum-jump extension for a valid index at maximum size. |

The accumulator bound concerns the matrix alone. The time bound begins with the supplied word. The definition `word` uses noncomputable queries. Costs for conversion, table evaluation, interpolation and producing the word are still open. The [audit](../HasseJumpAudit.lean) queues axiom queries and examples. The [Python replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_machine_replay.py) checks finite instances independently of Lean.

## Tranche 33 drafts

**PARTIAL and UNVERIFIED.** In `HasseJump.BinaryIndex` the first component of a cursor is a chronological string of decisions. The second is the lower endpoint of the corresponding interval, written least significant bit first. The [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_binary_index_replay.py) tests equality at the boundary, zero counts, high zeroes and empty inputs.

| Module | Draft result |
|---|---|
| [BinaryIndex](../MathProofs/HasseJump/BinaryIndex.lean) | `Answers` relates a prefix to the reverse of its zip with the keys. `seek_eq` compares the original index with the lower endpoint plus the zero count. `rank_eq` adds that count precisely on a one. Both agree with [PrefixRank](../MathProofs/HasseJump/PrefixRank.lean). |
| [BinaryIndexCost](../MathProofs/HasseJump/BinaryIndexCost.lean) | For $m$ questions and replies of at most $m+1$ bits, `lower_length` permits $m+1+k$ bits after $k$ steps. `cursor_size` bounds the pair by $9m+6$. The step pairs the answer with the input before branching. `run_time` charges $mT(x)$ plus a polynomial in the input code size when each prefix count takes at most $T(x)$ steps. |
| [SlotBinary](../MathProofs/HasseJump/SlotBinary.lean) | In `Clique.Slots.Machine`, `reply_correct` uses `query_bound` to justify $2n+1$ digits. `seek_word` and `rank_word` specialize the two directions. `rank_roundtrip` recovers the original arc matrix from the binary rank of any member of the requested size class. |
| [SlotBinary](../MathProofs/HasseJump/SlotBinary.lean) | `indexed_optimal` returns a minimum-jump list containing the requested subset at a valid index in the largest class. `indexed_time` includes vertex recovery in the bound with $m=2n$. It assumes polynomial access to the index and order matrix and a machine running the entire binary reply in the stated time. |

The count specification still uses noncomputable histogram queries. This draft does not supply a machine for them. See the [verification record](../../VERIFY-196.md#tranche-33) for the predecessor failures and the [audit](../HasseJumpAudit.lean) for the queued checks.

## Tranche 34 drafts

**PARTIAL and UNVERIFIED.** Signed counts can be evaluated modulo a power of two. The residue is exact at the root because the surviving family injects into short words. The program and the tests selecting root rows are inputs.

| Module | Draft result |
|---|---|
| [CountWord](../MathProofs/HasseJump/CountWord.lean) | `Represents` relates a word to an integer modulo $2^k$. `plus_spec` and `times_spec` preserve this relation. Multiplication folds over the multiplier from its highest digit. `exact_value` recovers a nonnegative result below the modulus. |
| [CountProgram](../MathProofs/HasseJump/CountProgram.lean) | Each instruction sums products of earlier entries and prepends the sum. `memory_spec` relates every cell to integer evaluation. After $s$ instructions `memory_size` bounds the code by $(s+2)(3k+2)+1$. `pts_run` costs the entire supplied program in every cost model. |
| [SlotIndex](../MathProofs/HasseJump/SlotIndex.lean) | `Clique.Slots.family_bound` uses the slot injection for an arbitrary finite family of feasible selections. The existing query bound is a special case. |
| [CountOutput](../MathProofs/HasseJump/CountOutput.lean) | `Reads` specifies the address of each root coefficient and the result of its row test. `sign_address` locates $(-1)^n$ among the original constants. At $k=2n+1$, `separator` handles arbitrary decisions under integer weights and `expression` handles one unconditioned histogram bin on a nonempty ranked presentation. `pts_finish` includes the final test-based selection and sign. |
| [CountIndex](../MathProofs/HasseJump/CountIndex.lean) | Under `Supplies`, `answers` resizes each count to $n^2+1$ digits using an independent matrix bound. `inverse` gives both directions for the $n^2$ row-major decisions, including noncovers. `walk_time` charges each prefix once for generation and once for arithmetic. |

If a prefix job takes time $T(x)$ and has code size at most $B(x)$, the time bound is $P(|x|)+n^2(T(x)+C(B(x)+1)^e)$ with polynomial access to the vertex count, mode and argument. The job includes the vertex count, instructions and flagged addresses. Computing the addresses, scores and flags remains part of generation. The bound leaves the cost of generating the signed tables and the separate interpolation procedure open.

See the [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_count_program_replay.py), [queued audit](../HasseJumpAudit.lean) and [verification record](../../VERIFY-196.md#tranche-34-checks).

## Tranche 35 drafts

**PARTIAL and UNVERIFIED.** The namespace is `HasseJump.CountProgram.Builder`. The finite compiler generates jobs for the maximum-score counter with integer weights. Its output is an ordinary program for the fixed-width evaluator from tranche 34.

| Module | Draft result |
|---|---|
| [CountBatch](../MathProofs/HasseJump/CountBatch.lean) | A name is the index at creation, starting with 0 for minus one and 1 for one. After $s$ lines its relative address is $s+1-i$. `keep_write` preserves valid references. `batch_spec` gives two names per key with the required value and its negative. |
| [CountTerms](../MathProofs/HasseJump/CountTerms.lean) | `seed_spec` scans legal orders of a bag. `tip_spec` emits signed units. `fork_spec` evaluates the two transfers by scanning the child keys and emitting one signed product per surviving triple. The line builder takes the keys and references only. |
| [CountSchedule](../MathProofs/HasseJump/CountSchedule.lean) | `assemble_spec` builds the left child, the right child and the parent. `job_reads` supplies the coefficient addresses and flags from the clipped numerical targets, original scores and decisions. `job_count` counts the winners in any decision fiber. `supplies` and `indices` give both index laws with this generator. |
| [CountLimits](../MathProofs/HasseJump/CountLimits.lean) | For bag bound $k$ and $A=(k+1)^k4^k$, both the target list and the set of weak bag orders have size at most $A$. `assemble_bounds` adds at most $2(2m+1)A$ lines over $m$ forks. A fork line has at most $A^3$ products, a tip line at most $A$, a negation line one. |
| [CountJobCost](../MathProofs/HasseJump/CountJobCost.lean) | `job_size` sets $k=5(w+1)+1$ for Hasse treewidth $w$ and bounds the code including unary addresses and Boolean flags. `reply_time` bounds the evaluation of a generated reply. `index_time` charges $n^2$ calls, each costing the generation time plus a polynomial in the proved size bound. |

The functions using `Finset.toList` and classical tests are noncomputable specifications. The draft leaves open the machine bound for generating the target lists, testing scores or emitting the instructions. It covers the pruned separator recurrence. The full score window, extrema program construction and rational interpolation remain separate.

See the [audit](../HasseJumpAudit.lean), [compiler replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_separator_program_replay.py) and [verification record](../../VERIFY-196.md#tranche-35-checks).

## Tranche 36 drafts

**PARTIAL and UNVERIFIED.** The namespace is `HasseJump.CountProgram.Guarded` except for the general indexing lemma. The prefix is a word in row-major order. The semantics still use the reversed list of zipped decisions.

| Module | Draft result |
|---|---|
| [CountMask](../MathProofs/HasseJump/CountMask.lean) | `allows_mask` tests exactly the decided positions. `allows_local` separates unconditioned legality from agreement with the routed ties. `allows_root` checks noncovers. |
| [CountGuard](../MathProofs/HasseJump/CountGuard.lean) | `resolve_shift` commutes filtering with the translation to relative addresses. `read_emit` preserves both names for every key, including rows filtered down to an empty sum. |
| [CountTemplate](../MathProofs/HasseJump/CountTemplate.lean) | `read_build` handles arbitrary initial programs. `specialize_prepare` identifies the complete filtered job with the previous compiler's output. `count_eq` gives exact prefix counts. `index_spec` gives both inverse laws for winning decision matrices. |
| [CountTemplateSize](../MathProofs/HasseJump/CountTemplateSize.lean) | Every mask has length at most $n^2$. At the empty prefix every product survives. With the previous $S,D,A,L$ and $G=L(n^2,5)$, `template_size` bounds the code by $H=n+1+G+L(S,L(D,G+2S+6))+L(A,S+5)+3$. |
| [CountTemplateCost](../MathProofs/HasseJump/CountTemplateCost.lean) | `pts_specialize` and `pts_count` cost the mask scan, filtering, root flags and signed evaluation. `BinaryIndex.pts_run` bounds both the time and output size of a binary walk with polynomial replies. `pts_index` applies it to the template. `index_time` charges preparation once. |
| [CountTemplateWidth](../MathProofs/HasseJump/CountTemplateWidth.lean) | `capacity_le` bounds $A$ by $Q(k+1)$. With $F=(w+2)^{73(w+1)}$, `prepared_time` gives $C(F(n+\lvert u\rvert+1))^e$ on the prepared input with argument $u$. Given a machine preparing the template in time $\tau(x)$ and polynomial access to the mode and argument, `width_time` gives $\tau(x)+C'(F(n+\lvert x\rvert+1))^{e'}$. |

`prepare` still uses finite set enumerations and classical tests. Its machine cost is open. The template concerns the pruned separator recurrence for maximum-score required subsets. The histogram and extrema cases remain separate. See the [audit](../HasseJumpAudit.lean), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_prefix_template_replay.py) and [verification record](../../VERIFY-196.md#tranche-36-checks).

## Tranche 37 drafts

**PARTIAL and UNVERIFIED.** The numerical generator is `HasseJump.CountProgram.Targets.generate`. Its input consists of the order and two matrices of signs and binary magnitudes. The numerical traversal clips negative entries to zero and ignores the prefix. The signed compiler still tests the original weights.

| Module | Draft result |
|---|---|
| [RankPeak](../MathProofs/HasseJump/RankPeak.lean) and [CountSchedule](../MathProofs/HasseJump/CountSchedule.lean) | `targetList` fixes the last-occurrence order in both pruning and the compiler. `mem_targetList` and `targetList_nodup` connect the list to the same finite sum. |
| [CountTrace](../MathProofs/HasseJump/CountTrace.lean) | `Traversal.journal_eq` reads the previous job and next result on a decrease in pending jobs. The $3n+1$ ticks produce $2f+1$ completions in postorder for $f$ forks. |
| [CountTraceCost](../MathProofs/HasseJump/CountTraceCost.lean) | `pts_journal` charges the single traversal. If $B$ bounds the original store size then $B+1+i(2B+20)+1$ bounds the store with its records after $i$ ticks. |
| [CountTargetList](../MathProofs/HasseJump/CountTargetList.lean) | `numericEq_iff` compares low-bit-first words including arbitrary high zeros. `unique_spec` gives equality of ordered lists after decoding. `value_best_unique` preserves the optimum. |
| [CountTargetInput](../MathProofs/HasseJump/CountTargetInput.lean) | `clipped_eq` gives the nonnegative weights. `pts_collectRows` costs extraction of node types, routed tip bits, numbered bags, targets, root permissions and flags from the recorded tables. |
| [CountTargetSpec](../MathProofs/HasseJump/CountTargetSpec.lean) | `generate_layouts` identifies the whole postorder with the layouts of `Sheets.selected`. `generate_length` bounds its length by $2n+1$. `root_spec` recovers the root layout and the baseline. |
| [CountTargetFlags](../MathProofs/HasseJump/CountTargetFlags.lean) | `Guarded.build_address` gives relative address $2j+1$ for the coefficient at zero-based row $j$, even after an arbitrary earlier program. `generate_root` and `complete_eq` recover both root fields. The latter takes the instruction list as given. |
| [CountTargetCost](../MathProofs/HasseJump/CountTargetCost.lean) and [AutomaticCost](../MathProofs/HasseJump/AutomaticCost.lean) | `Traversal.accepted_poly` charges the search and an arbitrary routine on its accepted input. `generate_time` gives $C((w+2)^{73(w+1)}(n+\lvert W\rvert+1))^e$ including padding and search. |
| [CountTargetOrder](../MathProofs/HasseJump/CountTargetOrder.lean) | On duplicate-free bags, `Guarded.tip_single` and `fork_single` replace the weak-order enumeration by compression of the target code. `tip_one` bounds a tip line by one product. `fork_pairs` bounds a fork line by the product of the child row counts. |

The single-order equalities use mathematical compression. This stage left the tests on the original weights, masks, child products and paired writes to the next tranche. See the [audit](../HasseJumpAudit.lean), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_target_trace_replay.py) and [verification record](../../VERIFY-196.md#tranche-37-checks).

## Tranche 38 drafts

**PARTIAL and UNVERIFIED.** The algorithm starts with a coded poset and a pair of matrices encoding sign bits and binary magnitudes. A true sign negates the magnitude. Missing sign bits default to false and missing magnitudes to zero. Each target in the numerical traversal has an exact witness. This permits a test of the original signed score at a tip using only sign bits, zero tests and the equalities of positions in the target code.

| Module | Role in the draft |
|---|---|
| [RankSchedule](../MathProofs/HasseJump/RankSchedule.lean) and [CountSeed](../MathProofs/HasseJump/CountSeed.lean) | `Sheets.Ready` propagates numerical correctness and bag conditions to both routed children. `exact_target` uses the one-score invariant to obtain an attaining witness. `seed_code` recovers its weak order and sign. `unclipped_iff` detects equality with the clipped score. |
| [CountTip](../MathProofs/HasseJump/CountTip.lean) and [CountTipCost](../MathProofs/HasseJump/CountTipCost.lean) | `leafLine_eq` identifies the masked product or empty sum at a tip. `pts_leafLine` charges the lookups, sign checks, permissions and parity, including signed representations of zero. |
| [CountFork](../MathProofs/HasseJump/CountFork.lean) and [CountForkCost](../MathProofs/HasseJump/CountForkCost.lean) | `joinLine_eq` preserves the ordered product list. `pts_joinLine` costs the nested scans, projections, degree checks, addition and the sign from projected classes. |
| [CountWrites](../MathProofs/HasseJump/CountWrites.lean) | With $m$ earlier instructions and $j$ rows following a target, its names are $(m+2j+2,m+2j+3)$. `writes_eq` gives both the appended instructions and the lookup invariant. `pts_writes` costs the two writes per row, including empty sums. |
| [CountEmission](../MathProofs/HasseJump/CountEmission.lean) and [CountEmissionSpec](../MathProofs/HasseJump/CountEmissionSpec.lean) | The postorder log stores offsets and child sheets. `emitAll_eq` identifies the instruction sequence. `template_eq` includes the root fields. `count_template` gives the exact number of winners with a given prefix of at most $n^2$ bits. |
| [CountEmissionCost](../MathProofs/HasseJump/CountEmissionCost.lean) | `pts_log` bounds the combined stack and log on arbitrary inputs. `pts_compile` gives a polynomial emitter on a supplied catalog with the original weights and vertex count. |
| [CountPreparationTime](../MathProofs/HasseJump/CountPreparationTime.lean) | `template_time`, `prefix_time` and `indexed_time` include the search and generation of the catalog. `indexed_spec` gives both inverse laws on winners and valid binary indices. |

For Hasse treewidth $w$, order size $n$, weights $W$ and argument $u$ the proposed bound is $C((w+2)^{73(w+1)}(n+|W|+|u|+1))^e$. The size estimate for the intermediate catalog uses the padded traversal. A single template serves every prefix in an indexing run. The objects are distinct maximum-score feasible required subsets, represented by row-major decision matrices. The next tranche generalizes the row layout to the full score window. See the [audit](../HasseJumpAudit.lean), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_emission_replay.py) and [verification record](../../VERIFY-196.md#tranche-38-checks).

## Tranche 39 drafts

**PARTIAL and UNVERIFIED.** In `HasseJump.CountProgram.Window` the internal set `H` must contain the weight of every relation of outdegree at most one, including pairs outside the covers. This is `Sheets.Spans`. The requested list `zs` may be empty, reordered, repeated or contain scores outside `H`. A feasible required subset contributes once to its score regardless of how many linear extensions realize it.

| Module | Role in the draft |
|---|---|
| [CountSchedule](../MathProofs/HasseJump/CountSchedule.lean), [CountLimits](../MathProofs/HasseJump/CountLimits.lean), [CountTemplate](../MathProofs/HasseJump/CountTemplate.lean), [CountTemplateSize](../MathProofs/HasseJump/CountTemplateSize.lean) | `assembleFor_spec` takes an ordered row layout and an expansion identity. `assembleFor_bounds` charges any common bound on the number of keys large enough for the bag states. `read_buildRows` specializes a masked program to a prefix and `narrow_buildRows` controls mask lengths. The pruned layout remains a specialization. |
| [RankCache](../MathProofs/HasseJump/RankCache.lean) and [CountWindow](../MathProofs/HasseJump/CountWindow.lean) | `Sheets.keyList` pairs all states with sorted scores and removes duplicates. `expansion` and `reads` connect the resulting addresses to the signed measure at each requested score. `exact_bin` uses the slot bound for a $2n+1$ bit result. `count_bin` and `index_bin` use the $n^2+1$ bit adapter and the general [family inverse](../MathProofs/HasseJump/CountIndex.lean). |
| [CountHistogram](../MathProofs/HasseJump/CountHistogram.lean) | A `Packet` stores the vertex count, noncover mask, guarded program and list of root flag lists. `histogram_eq` gives conditioned counts in request order. `column_eq` extracts any valid column as a template. The prefix is zipped with all ordered pairs, so extra bits have no effect. |
| [CountHistogramCost](../MathProofs/HasseJump/CountHistogramCost.lean) | `pts_outputs` computes the fixed-width memory once before mapping the readouts. `pts_histogram` includes prefix specialization. `pts_indexed` selects a column and runs the binary cursor, recomputing the cells as the prefix changes. |
| [CountWindowSize](../MathProofs/HasseJump/CountWindowSize.lean) and [CountWindowTime](../MathProofs/HasseJump/CountWindowTime.lean) | `plan_bound` and `packet_size` control the shared program and separate output lists. `prepared_time` transfers this size bound to polynomial routines on a supplied packet, including `histogram_time` and `indexed_time`. |
| [CountWindowSeed](../MathProofs/HasseJump/CountWindowSeed.lean) | `leaf_eq` and `joinTerms_eq` use the entries of the comparison code as labels. Compression preserves ties and legality, and the number of distinct labels determines the sign. The generator compares the full state and original signed score with the requested row. |
| [CountWindowRun](../MathProofs/HasseJump/CountWindowRun.lean) | `emitTree_eq` uses the bag and endpoint conditions from `Ready`. `compile_eq` identifies the generated packet with the specification. `compile_size`, `compiled_counts` and `compiled_index` give the size bound, histogram and two inverse laws. `bySize_eq` covers all $n+1$ cardinalities. `byScore_eq` uses sign and magnitude matrices and the interval $[-M,M]$, where $M$ sums absolute weights over all ordered pairs. |
| [CountWindowSparse](../MathProofs/HasseJump/CountWindowSparse.lean) | `mem_sparse` identifies the distinct row sums with exactly the scores of relations of outdegree at most one. `sparse_span` and `sparse_le` give the least set satisfying `Spans`. `bySparse_eq` uses this internal set with signed binary input and any list of requests. The set can include scores of infeasible relations. |

Let $k=5(w+1)+1$ at Hasse treewidth $w$. For $h=|H|$ there are at most $a=(k+1)^k4^k h$ rows per bag, $2(2n+1)a$ instructions altogether and $a^3+a+1$ products per line. For $m$ requests the draft time bound after preparation is $C((w+2)^{73(w+1)}(n+h+m+|u|+1))^e$. The argument $u$ is a prefix for the histogram or a column number, mode and word for the cursor. The generation cost is still open. The interval length can be exponential in the encoded weights. The [audit](../HasseJumpAudit.lean) queues executable examples. See the [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_window_replay.py) and [verification record](../../VERIFY-196.md#tranche-39-checks).

## Tranche 40 drafts

**UNVERIFIED.** The failed build stopped at [RankCache](../MathProofs/HasseJump/RankCache.lean). The replacement proof of `Sheets.keyList_set` passes explicitly between membership in a deduplicated list product and membership in the finite set product. It uses `Finset.mem_sort` for the score coordinate. See the [coordinator report and handoff](../../VERIFY-196.md#tranche-40).

The statements below are in `HasseJump.CountProgram.Window` except where indicated. Let $E$ denote the covers, $W$ the encoded signed weights, and $v_E$ the weights with all noncovers zeroed. Put $h=|\mathrm{sparse}(v_E)|$. The counted objects are distinct feasible required subsets of covers. One subset can have several realizing extensions.

| Source | Main statements and dependencies |
|---|---|
| [CountDistinct](../MathProofs/HasseJump/CountDistinct.lean) and [CountTargetList](../MathProofs/HasseJump/CountTargetList.lean) | `CountProgram.Distinct.decode` identifies a reverse scan with deduplication after decoding. `pts_keep` charges it given a polynomial equality test. Numerical targets retain their old interface. |
| [CountScoreCode](../MathProofs/HasseJump/CountScoreCode.lean) and [CountSparseRun](../MathProofs/HasseJump/CountSparseRun.lean) | `Scores.decode` subtracts two little-endian binary values. Cross addition compares codes with unequal padding or common offsets. `scan_nodup`, `generate_eq` and `generate_length` identify one representative per distinct row sum, including zero on the empty input. |
| [CountSparseCost](../MathProofs/HasseJump/CountSparseCost.lean) | `Scores.partial_length` uses the zero option to bound each accumulator by the final number of sums. With input size $B$ for the weights, the two words each have at most $B+2+i$ bits after $i$ rows. `partial_size` and `runs_foldl_bound` yield `generate_time` without supplying a bound on the number of sums. |
| [CountCoverScores](../MathProofs/HasseJump/CountCoverScores.lean) and [CountCoverCost](../MathProofs/HasseJump/CountCoverCost.lean) | `mem_onArcs` characterizes the sums after masking by any arc set. `onArcs_le` proves inclusion in every spanning window for every completion agreeing on those arcs. For covers, `family_effective`, `trimmed_counts` and `trimmed_index` preserve the original families, prefix counts and both inverse laws. `Scores.covered_cost` charges masking and generation in terms of $n+\lvert W\rvert+h$. |
| [CountScoreOrder](../MathProofs/HasseJump/CountScoreOrder.lean) and [RealizationCost](../MathProofs/HasseJump/RealizationCost.lean) | `Refinement.pts_refine` charges stable partitions on coded types. `Scores.ordered_eq` and `ordered_cost` give the increasing order used by `Sheets.keyList` and polynomial time and size. |
| [CountWindowCatalog](../MathProofs/HasseJump/CountWindowCatalog.lean) | `Catalog.generate_eq` retains the permissions, tags, bag order and routed tip bits from the numerical traversal. It replaces the old targets by the ordered state and score products. Distinct bag entries allow capping the largest state universe at $n$ positions. |
| [CountWindowFlags](../MathProofs/HasseJump/CountWindowFlags.lean) | `Catalog.root_eq` identifies the last sheet. `outputs_eq` uses the positive address $2j+1$ of root row $j$ for every request. `complete_eq` supplies the arithmetic field of the trimmed packet and recovers that packet exactly. |
| [CountCatalogCost](../MathProofs/HasseJump/CountCatalogCost.lean) and [CountCatalogTime](../MathProofs/HasseJump/CountCatalogTime.lean) | `Catalog.generate_cost` uses the same padding as the accepted numerical input. `prepare_time` bounds preparation from the order, weights and binary requests $Z$ by $C((w+2)^{73(w+1)}(n+\lvert W\rvert+h+\lvert Z\rvert+1))^e$. Neither $h$ nor the Hasse treewidth $w$ is supplied. |

**Cost hypothesis at tranche 40.** `Catalog.query_time` requires both `PTS M emit` and `Catalog.CorrectEmitter emit`. The latter demands exact agreement with the recursive instruction list on generated sheets. Under those hypotheses, a polynomial postprocessor such as `pts_histogram` or `pts_indexed` adds its argument size inside the bound. The following tranche supplies this emitter in draft. See the [queued audit](../HasseJumpAudit.lean) and [finite checks](../../VERIFY-196.md#tranche-40-checks).

## Tranche 41 drafts

**UNVERIFIED.** In [CountDistinct](../MathProofs/HasseJump/CountDistinct.lean), the prefix size estimate follows by cancelling one from the append identity after using the positive cost of the dropped suffix. In [ExtremaSides](../MathProofs/HasseJump/ExtremaSides.lean), equality of the two measures is pointwise in the test and the labeling. Agreement of the colour groups gives the same witnesses and free slots.

[CountSeed](../MathProofs/HasseJump/CountSeed.lean) uses the same distinct-key scan to count comparison classes. [BinaryRun](../MathProofs/HasseJump/BinaryRun.lean) supplies a common binary sum identity for the two signed totals and for generating size labels.

The shared code is in `HasseJump.CountProgram.Postorder`. Its numerical specialization remains in `Targets`. The full signed implementation uses `Window.Catalog`.

| Source | Main statements and dependencies |
|---|---|
| [CountWrites](../MathProofs/HasseJump/CountWrites.lean), [CountEmission](../MathProofs/HasseJump/CountEmission.lean), [specification](../MathProofs/HasseJump/CountEmissionSpec.lean) and [cost](../MathProofs/HasseJump/CountEmissionCost.lean) | `Postorder.writes_eq` assigns both names for each row, including empty sums. `Valid` requires unique decoded rows and local agreement with the recursive compiler. `emitAll_eq` turns that into equality of the entire instruction list. `pts_log` and `pts_emitAll` bound stack, log and emission on arbitrary coded sheets. |
| [CountWindowTip](../MathProofs/HasseJump/CountWindowTip.lean) and [cost](../MathProofs/HasseJump/CountWindowTipCost.lean) | `Tip.matching_iff` tests both degree bounds on tied arcs. `Tip.totalWeight_eq` identifies the difference of the two sums with the signed score. `leafLine_eq` tests the order, both degree vectors and exact score before emitting a masked product. `pts_leafLine` charges the scans, binary folds and comparison. |
| [CountWindowJoin](../MathProofs/HasseJump/CountWindowJoin.lean) and [cost](../MathProofs/HasseJump/CountWindowJoinCost.lean) | `joinLine_eq` distributes both scans over singleton child lists in order. When the signed scores sum to the target, setting all three scores to zero preserves the remaining state and sign calculation. `pts_joinLine` reuses the numerical transfer. |
| [CountWindowEmission](../MathProofs/HasseJump/CountWindowEmission.lean) | `row_code` obtains a labeling from a state in the universe. No feasible subset is assumed. `validRows` supplies the local obligations. `emitProgram_eq` uses the masked original weights to prove `CorrectEmitter`. `pts_emitProgram` supplies the cost hypothesis. |
| [CountCatalogCost](../MathProofs/HasseJump/CountCatalogCost.lean) and [CountCatalogTime](../MathProofs/HasseJump/CountCatalogTime.lean) | `raw_cost` retains the ordered words for reuse. `rawPipeline` charges generation and a polynomial final operation. `attach_time` charges construction of the whole packet. `assemble` identifies that packet with `trimmed` when the emitter is correct. |
| [CountWindowQuery](../MathProofs/HasseJump/CountWindowQuery.lean) | `buildPacket_eq`, `counts_eq` and `cursor_spec` give the recursive packet, the conditioned count in every requested column and both inverse laws for each valid column. `buildPacket_time`, `counts_time` and `cursor_time` start from the order, signed binary weights and binary score requests. |
| [CountWindowSpectrum](../MathProofs/HasseJump/CountWindowSpectrum.lean) | `spectrum_eq` returns the ordered scores and conditioned counts. `spectrum_covers` includes every feasible score. `spectrum_time` charges the reuse of the generated score words without external requests. |
| [CountWindowSizes](../MathProofs/HasseJump/CountWindowSizes.lean) | `sizeWindow` bounds the number of scores by $n+1$. The generated input uses one-bit unit weights and all $n+1$ size requests. The statements `sizeCounts_eq` and `sizeCursor_spec` specialize the family and both inverse laws to cardinality. The bounds `sizeCounts_time` and `sizeCursor_time` use $n+\lvert u\rvert+1$ in place of the full query size. |

For Hasse treewidth $w$, the proposed query bound is $C((w+2)^{73(w+1)}(n+\lvert W\rvert+h+\lvert Z\rvert+\lvert u\rvert+1))^e$ with encoded sizes for weights, requests and query argument. The spectrum drops the request term. The number $h$ of distinct sums on cover subsets of outdegree at most one can be exponential. Counts refer to distinct feasible required subsets. See the [audit](../HasseJumpAudit.lean), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_window_emission_replay.py) and [handoff](../../VERIFY-196.md#tranche-41-checks).

## Tranche 42 drafts

**UNVERIFIED.** The coordinator reported one failure on tranche 41. In [ExtremaShadow](../MathProofs/HasseJump/ExtremaShadow.lean), `banks_sep` now binds the common vertex before the hypotheses of membership in the two child supports. The earlier diagnostics in `CountDistinct` and `ExtremaSides` cleared.

The first seven modules below use `HasseJump.Extrema.Program`. The last two use `HasseJump.Clique.Slots.Packets`.

| Module | What the draft establishes |
|---|---|
| [ExtremaLines](../MathProofs/HasseJump/ExtremaLines.lean) | `orderLine_spec`, `unaryLine_spec` and `jointLine_spec` express sums over weak orders and child keys as lists of signed products. A compatible joint order gives a separate product even if other orders use the same addresses. |
| [ExtremaAssembly](../MathProofs/HasseJump/ExtremaAssembly.lean) | `assemble` propagates future links down and emits batches in postorder. The output keys depend only on the support, colours and vertex count. |
| [ExtremaAssemblySpec](../MathProofs/HasseJump/ExtremaAssemblySpec.lean) | `assemble_spec` preserves earlier names and identifies both signs of every coefficient of `build`. It allows an arbitrary initial program retaining the constants. |
| [ExtremaProgramBounds](../MathProofs/HasseJump/ExtremaProgramBounds.lean) | With $A=(2k+1)^{2k}2^{2k}(n+1)$ and $J=(4k+1)^{4k}$, `assemble_bounds` gives at most $2LA$ additional lines and at most $A^2J+A+2$ products per new line. The final address bound includes the two constants. |
| [ExtremaPacket](../MathProofs/HasseJump/ExtremaPacket.lean) | `full_reads` discharges the address and flag premise of `CountProgram.expression`. `bins_ranked` and `bins_covers` give the entire histogram from a common memory of $2n+1$-bit words. The empty carrier reads the initial unit. |
| [ExtremaOptimum](../MathProofs/HasseJump/ExtremaOptimum.lean) | `report_correct` gives the histogram and the jump number. `pts_report` costs the evaluation and scan for the highest positive degree. |
| [ExtremaPacketCost](../MathProofs/HasseJump/ExtremaPacketCost.lean) | `prepare_size` counts the unary addresses, degrees and instructions. `report_time` gives a polynomial in $S(n,k,L)=n+L+(2k+1)^{2k}2^{2k}+J$ for the cost from the prepared packet. |
| [SlotPackets](../MathProofs/HasseJump/SlotPackets.lean) | [Slots.probe_ranked](../MathProofs/HasseJump/SlotTables.lean) supplies a ranked presentation for every set of private leaves. `read_eq` identifies all in-range evaluations of each binary histogram. `queryGrid_eq` substitutes the finite grid into the rational extraction and handles conflicting decisions. |
| [SlotPacketCost](../MathProofs/HasseJump/SlotPacketCost.lean) | `grid_size` and `grid_time` bound the entire rectangle and the machine time to evaluate its histograms. With $w=(2n)^2$, both bounds are polynomial in $2n+1+S(n+w,k+2,L(1+4w))$. |

The compiler uses finite sets and classical enumeration. The machine input to `report` or `Packets.run` is numeric. Generating these packets from coded expressions, orientation and conversion, and implementing rational evaluation and extraction still need machine bounds. The family counts distinct required subsets. Multiple extensions can realize the same subset. See the [audit](../HasseJumpAudit.lean), [finite replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_extrema_program_replay.py) and [verification notes](../../VERIFY-196.md#tranche-42).

## Tranche 43 drafts

**UNVERIFIED.** The previous build cleared `Extrema.banks_sep`. In [CountOutput](../MathProofs/HasseJump/CountOutput.lean) the proof of `output_eq` isolates a single empty or singleton product list. [SlotCorrect](../MathProofs/HasseJump/SlotCorrect.lean) rewrites the range entries before the row length, proves the unique-candidate implication in both directions, and evaluates the initial square at the two slot offsets.

The arithmetic modules use `HasseJump.CountWord`. The endpoint lemma is in `HasseJump.Clique.Slots.Grid` and the rest of the new code is in `HasseJump.Clique.Slots.Packed`.

| Modules | Main statements |
|---|---|
| [CountFolds](../MathProofs/HasseJump/CountFolds.lean) | `Lift` relates a word to a rational specification by an integer witness. `Lift.total` and `Lift.product` propagate congruences along range folds. `pts_total` and `pts_product` charge every prefix. |
| [CountPacking](../MathProofs/HasseJump/CountPacking.lean) and [CountQuotient](../MathProofs/HasseJump/CountQuotient.lean) | `packed_lt` and `block_eq` use the existing positional encoding. `quotient_eq` decides one high bit at a time by exact comparison of a full product. `pts_block` and `pts_quotient` are polynomial on arbitrary words. |
| [SlotEndpoints](../MathProofs/HasseJump/SlotEndpoints.lean) and [SlotDenominator](../MathProofs/HasseJump/SlotDenominator.lean) | `endpoint_delta` evaluates the leading or constant functional on a product vanishing at the other nodes. `squareRow_eq`, `denom_pos` and `denom_le` express a positive denominator by natural distances and bound its bit width. |
| [SlotWeights](../MathProofs/HasseJump/SlotWeights.lean) and [cost](../MathProofs/HasseJump/SlotWeightsCost.lean) | `weightWord_spec` multiplies the desired weight by the full denominator. `pts_weightWord` forms both endpoint weights using the same range products and one conditional factor. |
| [SlotPackedValue](../MathProofs/HasseJump/SlotPackedValue.lean) | At $B=2^{2n+1}$, `project_eq` evaluates the augmented histograms and imposes the two slot tests. The packed value is $\sum_{j=0}^n c_j B^j$. The slot injection gives `count_small` for each final digit. |
| [SlotPackedArithmetic](../MathProofs/HasseJump/SlotPackedArithmetic.lean) | `numerator_spec` and `denominator_le` yield `extractWord_eq`. For $u,v$ marked slots and $m=2n+1$, the working width is $(n+1)m+2((u+1)^2+(v+1)^2)(m+u+v+1)+1$. Division follows the exact recovery of the numerator and denominator. |
| [SlotPackedQuery](../MathProofs/HasseJump/SlotPackedQuery.lean) and [cost](../MathProofs/HasseJump/SlotPackedCost.lean) | `histogram_eq` identifies all $n+1$ words with the counts in the conditioned families. Conflicts use a missing grid and give all zeroes. `prepare_size` and `histogram_time` use the same scale $E$ as `Packets.grid_time`. |
| [SlotPackedIndex](../MathProofs/HasseJump/SlotPackedIndex.lean) and [SlotPackedWalk](../MathProofs/HasseJump/SlotPackedWalk.lean) | `readColumn_eq` identifies the exact padded word of [Machine.reply](../MathProofs/HasseJump/SlotBinary.lean) for $j\le n$. `column_time` and `reply_time` include division and field extraction. Given generation time $T(x)$ for the grid and requested column on each prefix, `walk_time` and `optimal_time` give $P(|x|)+2n(T(x)+C(E+1)^e)$ for ranking, recovery or optimal vertex output. The last case requires the generator to include the optimal column. |

Generation from coded expressions, orientation and conversion still need machine bounds. This draft counts distinct feasible required subsets. Several extensions may realize the same subset. See the [queued audit](../HasseJumpAudit.lean), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_packed_replay.py) and [handoff](../../VERIFY-196.md#tranche-43).

## Tranche 44 drafts

**UNVERIFIED.** The new declarations are in `HasseJump.Clique.Slots.Syntax` except for the shared results named below. The input is a palette bound, a carrier size and a postorder tape. The named leaf instruction records an index. In the anonymous tape each leaf occurrence creates a fresh vertex. No vertex names, masks or requested degrees go to the unconditioned solver.

| Modules | Main statements |
|---|---|
| [SlotPrefixMask](../MathProofs/HasseJump/SlotPrefixMask.lean) | `hit_iff`, `prefix_disjoint` and `dimension_eq` identify each chronological bit with a mark of the reversed request. Absent positions give no marks. Bits beyond $2n$ do not enter either dimension. |
| [SlotTables](../MathProofs/HasseJump/SlotTables.lean), [SlotSyntax](../MathProofs/HasseJump/SlotSyntax.lean) and [SlotProbeSize](../MathProofs/HasseJump/SlotProbeSize.lean) | `Slots.probeLeaves_perm` groups leaves by direction. `star_code` emits private sinks before sources. `Slots.probe_nodes` charges four nodes for every added leaf, using the disjoint supports at a fork. |
| [SlotSyntaxGrid](../MathProofs/HasseJump/SlotSyntaxGrid.lean) and [SlotSyntaxCost](../MathProofs/HasseJump/SlotSyntaxCost.lean) | `expand_eq` identifies each generated tape with the anonymous probe. With $u$ zeroes and $v$ ones, `expand_length` gives $L+4(au+bv)$ instructions at $(a,b)$ before deletion. `requests_shape` and `pts_requests` cover the whole $(u+1)$ by $(v+1)$ grid. |
| [SlotPrune](../MathProofs/HasseJump/SlotPrune.lean) | `clean_spec` relates the cleaned subtree to the original arcs outside its future rectangles. `clean_correct` preserves the presentation and makes every retained link disjoint from its child's arcs. `clean_nodes` bounds the remaining length. |
| [SlotShadowTape](../MathProofs/HasseJump/SlotShadowTape.lean) and [SlotShadowSpec](../MathProofs/HasseJump/SlotShadowSpec.lean) | `Shadows.scan_term` works over arbitrary pending siblings and output suffixes. A fork duplicates the top mask and a paint pulls both indices back. At a link the old mask decides deletion. `Shadows.normalize_eq` identifies the reverse scan with `clean` at an empty mask. |
| [SlotShadowSize](../MathProofs/HasseJump/SlotShadowSize.lean) and [SlotShadowCost](../MathProofs/HasseJump/SlotShadowCost.lean) | `Shadows.scan_size` bounds the stack after $m$ instructions by $2m+1$ masks of at most $r^2$ bits, even on malformed tapes. `Shadows.pts_normalize` uses [Machine.pts_square and Machine.pts_cell](../MathProofs/HasseJump/SlotMachine.lean) to cost the pass. |
| [SlotSyntaxEvaluation](../MathProofs/HasseJump/SlotSyntaxEvaluation.lean) | Assuming `Correct solve`, `responses_eq` recovers every padded word of the prepared grid. `counts_eq` gives each conditioned count. `expand_zero` and `corner_best` supply the global optimum directly from the same grid. |
| [SlotSyntaxWalk](../MathProofs/HasseJump/SlotSyntaxWalk.lean) | `reply_eq` and `walk_eq` give the replies and cursor of the existing binary walk. `roundtrip` recovers a feasible required subset of a specified size after ranking it. `optimal_correct` realizes a valid optimal index by a minimum-jump extension. |
| [SlotSyntaxBounds](../MathProofs/HasseJump/SlotSyntaxBounds.lean), [SlotSyntaxTime](../MathProofs/HasseJump/SlotSyntaxTime.lean) and [SlotSyntaxIndexCost](../MathProofs/HasseJump/SlotSyntaxIndexCost.lean) | `Within` bounds time and output size by a polynomial in a given size measure. `Within.map` keeps a common palette parameter through both maps. `counts_time`, `reply_time`, `walk_time` and `optimal_time` charge $g(k+2)$ alongside the encoded input size. |
| [SlotSyntaxCompiler](../MathProofs/HasseJump/SlotSyntaxCompiler.lean) | `Compiles` requires only the correct vertex count and numerical bins for an irredundant ranked presentation. `bins_unique` uses [Packed.same_word](../MathProofs/HasseJump/SlotPackedIndex.lean) to recover fixed-width words. `reduced_correct` and `reduced_time` compose normalization, emission and evaluation. `index_bounds` packages the three cost conclusions. |

A concrete emitter satisfying both `Compiles` and the time and size bound remains open. The grid construction uses a supplied directed expression. Finding it, orientation and conversion have separate cost obligations. See the [queued audit](../HasseJumpAudit.lean), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_syntax_replay.py) and [handoff](../../VERIFY-196.md#tranche-44).

## Tranche 45 drafts

**UNVERIFIED.** The declarations are in `HasseJump.Clique.Slots.Syntax.Compiler`. The emitter takes a palette bound and an anonymous postorder tape. Only the correctness proof refers to the original vertices and their strict ranking.

| Modules | Main statements |
|---|---|
| [SlotColours](../MathProofs/HasseJump/SlotColours.lean) and [SlotBanks](../MathProofs/HasseJump/SlotBanks.lean) | `number_presents` and `number_fresh` transport a presentation by an injection into the natural numbers. `mark_term` handles pending siblings and `annotate_eq` identifies the leaf count and bank at every position. |
| [SlotOrdering](../MathProofs/HasseJump/SlotOrdering.lean) | `pinId_injective` and `rowCode_injective` distinguish visible tokens and keys. Degree comes first, then twice each rank plus its free bit. `order_perm` preserves all rows and `sortedLine_spec` preserves every contribution to a joint line. |
| [SlotBlock](../MathProofs/HasseJump/SlotBlock.lean) | `locate_eq`, `append_block` and `block_tags` allow a dummy prefix of the correct length when computing names, signed writes and root tags. |
| [SlotAtomic](../MathProofs/HasseJump/SlotAtomic.lean) and [SlotLocal](../MathProofs/HasseJump/SlotLocal.lean) | `atom_spec` uses uniqueness of the weak order on at most one vertex. `rules` receives the palette and carrier sizes, current line count, marked opcode and two child frames. It returns the occupied colours, instructions and tags. |
| [SlotRegisters](../MathProofs/HasseJump/SlotRegisters.lean) and [SlotTransitions](../MathProofs/HasseJump/SlotTransitions.lean) | `read_content` transports the signed sum to the numerical order. `finish_node` installs the result. `atomic_row`, `paint_row`, `link_row` and `fork_row` establish the local hypotheses, using freshness to remove the future mask at each link. |
| [SlotCompile](../MathProofs/HasseJump/SlotCompile.lean) | `run_term` preserves old names across arbitrary pending siblings. `read_bin` and `bins_eq_prepare` identify the answers, including the separate zero-carrier packet. `compiles` supplies the previous interface and `correct` gives `Syntax.Correct (Syntax.reduced emitter)`. |
| [SlotBlockSize](../MathProofs/HasseJump/SlotBlockSize.lean) and [SlotStackSize](../MathProofs/HasseJump/SlotStackSize.lean) | For palette bound $r$ put $R=(2r+1)^{2r}2^{2r}$, $J=(4r+1)^{4r}$ and $A=R(n+1)$. With $n$ leaves, `rules_bound` adds at most $2A$ lines with at most $A^2J+A+2$ products each. `scan_limits`, `scan_size` and `run_size` cover every prefix, even with missing children or colours outside the palette. |
| [SlotBankCost](../MathProofs/HasseJump/SlotBankCost.lean), [SlotCompilerCost](../MathProofs/HasseJump/SlotCompilerCost.lean) and [SlotCompilerTime](../MathProofs/HasseJump/SlotCompilerTime.lean) | `pts_annotate` costs the reverse scan. `emitter_size` is independent of any local time assumption. `pts_request` and `pts_commit` account for the stack operations. Given `Within M (charge allowance) rules`, `scan_time`, `compiler_time` and `index_time` propagate the allowance $g(r)=R+J$ through both scans and the earlier grid and walks. |

At tranche 45 the formal machine cost of enumerating the local block remained open. A supplied directed expression is still an input. Counts refer to distinct feasible required subsets, which can have multiple realizing extensions. See the [queued audit](../HasseJumpAudit.lean), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_compiler_replay.py) and [handoff](../../VERIFY-196.md#tranche-45).

## Tranche 46 drafts

All names below are in `HasseJump.Clique.Slots.Syntax.Compiler`. For a request with palette bound $r$, write $g(r)=(2r+1)^{2r}2^{2r}+(4r+1)^{4r}$. The [audit](../HasseJumpAudit.lean) queues the new declarations in `LocalRuleAudit`.

| Module | Role in the proof |
|---|---|
| [SlotDigits](../MathProofs/HasseJump/SlotDigits.lean) and [SlotOrdering](../MathProofs/HasseJump/SlotOrdering.lean) | `dense_lookup` recovers a retained word after compression. `encode_mem` and `decode_mem` relate words to keys. The revised `order` decodes degree-prefixed numerical rows directly. `order_codes` recovers their codes and `order_perm` covers the full table once. |
| [SlotSorting](../MathProofs/HasseJump/SlotSorting.lean) and [SlotJointWords](../MathProofs/HasseJump/SlotJointWords.lean) | `pts_sortedLine` charges stable partitions by principal downsets. `jointWords_perm` identifies the unflagged catalogue with all weak orders on both banks. `fromWords_eq` preserves each occurrence of a product, including duplicates. |
| [SlotPairedWrites](../MathProofs/HasseJump/SlotPairedWrites.lean) | `labelled_eq` attaches the two names determined by the row position. `assemble_eq` identifies the reverse traversal, address subtraction, second write and degree tags with `block`. `pts_assemble` charges these operations given the row and line computations. |
| [SlotSupports](../MathProofs/HasseJump/SlotSupports.lean) and [SlotDigitCost](../MathProofs/HasseJump/SlotDigitCost.lean) | `supports_small` bounds the dimensions needed after the palette check. A paint may remove one old colour. `pts_orders` and `pts_rows` cap every dimension at $4r$. `power_allowance` bounds the padding $(8r+1)^{4r}$ by $g(r)^2$. |
| [SlotTests](../MathProofs/HasseJump/SlotTests.lean) and [SlotViewCost](../MathProofs/HasseJump/SlotViewCost.lean) | `Check` gives Boolean tests for semantic predicates on coded arguments. `LevelCost.compressRank` counts distinct lower values. `Readable` charges rank and free-bit queries. `check_view` reduces equality to the visible tokens. |
| [SlotPaintCost](../MathProofs/HasseJump/SlotPaintCost.lean), [SlotLinkCost](../MathProofs/HasseJump/SlotLinkCost.lean) and [SlotContribution](../MathProofs/HasseJump/SlotContribution.lean) | `pts_extreme` reads the common rank of all winners. `check_ready` decides uniqueness and freedom. `pts_link` handles absent, strict and tied endpoints. `pts_contribution` checks both child restrictions and uses the parity of the three level counts. |
| [SlotLineScan](../MathProofs/HasseJump/SlotLineScan.lean) and [SlotDispatch](../MathProofs/HasseJump/SlotDispatch.lean) | `pairScan_eq` enumerates both named child rows and joint words. `dispatch_eq` identifies each requested line under the palette guard. `pts_dispatch` bounds the full case split on arbitrary requests. |
| [SlotRulesTime](../MathProofs/HasseJump/SlotRulesTime.lean) | `generate_eq` matches `rules` including rejection. `pts_padded` and `HasseJump.Frontier.unpadPower` pay for the padding. `rules_time` supplies `Within M (charge allowance) rules`, the premise of the earlier compiler and indexing bounds. `emission_time` and `indexing_time` specialize them. |
| [SlotExpressionTime](../MathProofs/HasseJump/SlotExpressionTime.lean) | `evaluate_covers` gives the binary histogram and jump number after normalization of one tape. `evaluate_time` uses $g(k)$. `expression_fpt` uses the supplied palette $k$ as the parameter, charging $g(k+2)$ for conditioned counts, both directions of the index walk and optimal vertex recovery. |

The cost statements apply to all coded inputs. The interpretation requires a presentation of the directed covers, plus the relevant query data. The formal specification retains classical choices. These drafts do not extract an executable compiler or charge for finding an expression. Counts and indices refer to distinct feasible required subsets. See the [independent replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_digits_replay.py) and [checks](../../VERIFY-196.md#tranche-46-checks).

## Tranche 47 drafts

**UNVERIFIED.** The new namespace is `HasseJump.Clique.Slots.Syntax.Orientation`. Input `Data` supplies a `PosetCode`, the palette bound and the named postorder tape. A correctness hypothesis connects that tape to an undirected term presenting the cover graph. The time bounds hold on all coded requests.

| Source | Role |
|---|---|
| [SlotColours](../MathProofs/HasseJump/SlotColours.lean) and [OrientPalette](../MathProofs/HasseJump/OrientPalette.lean) | `Compiler.number` now accepts a general target palette. `Compiler.encode_number` specializes it to named tapes. `index_injective` packs a base label and two bits into a bounded index. `links_code` and `paints_code` reverse each semantic pass for postorder. |
| [OrientFrames](../MathProofs/HasseJump/OrientFrames.lean) and [OrientJoin](../MathProofs/HasseJump/OrientJoin.lean) | `Displays` relates rows to vertices in both directions. `outside_eq` tests absence from a child or union, and `faces_eq` recovers the child's oriented colours. `pairs_eq` and `live_eq` match the two witness scans, yielding `passes_eq`. |
| [OrientTape](../MathProofs/HasseJump/OrientTape.lean) and [OrientCorrect](../MathProofs/HasseJump/OrientCorrect.lean) | `annotate_named` keeps leaf names in the bank scan. `scan_term` appends the directed code in any stack and output context. `translate_eq`, `directed_covers` and `translate_length` give a named presentation on $4k$ colours with at most $L(4k+1)^2$ instructions. |
| [OrientTests](../MathProofs/HasseJump/OrientTests.lean) and [OrientBlocks](../MathProofs/HasseJump/OrientBlocks.lean) | `pts_crosses` scans decorated pairs against the cover matrix. `pts_live` reads the old colours at the whole cut. `pts_emit` excludes prior output from the request. `pts_step` also accounts for the stack update and append. |
| [OrientSpace](../MathProofs/HasseJump/OrientSpace.lean) and [OrientTime](../MathProofs/HasseJump/OrientTime.lean) | `repaint_size` charges at most $rj$ extra units to repaint $r$ rows with colour $j$. `advance_size` bounds the total row count and size growth. `scan_size` controls every prefix, including missing children. `pts_translate` combines bank marking and emission. |
| [OrientQueries](../MathProofs/HasseJump/OrientQueries.lean) and [OrientQueryTime](../MathProofs/HasseJump/OrientQueryTime.lean) | `report_eq` uses zero copies to erase names. `conditioned_eq` gives every size under a prefix. `rank_seek` and `seek_rank` give the two inverse laws. `first_correct` takes the empty binary word for zero. `undirected_fpt` uses the original $k$ as parameter with allowances $g(4k)$ and $g(4k+2)$. |
| [OrientRepresentatives](../MathProofs/HasseJump/OrientRepresentatives.lean) | `vertices_eq` factors through the order and the binary value. `exact_bumps` upgrades containment to equality at the maximum. `vertices_correct` recovers the index by ranking the actual bumps. `rank_actual` and `rerank` identify the binary rank from these flags even on a second presentation. `same_list` allows different expressions with different palette bounds for the same numbered order. |

The index counts maximum bump sets when the optimal column is selected. It yields one representative of each set. See the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-47-replays) and [pending audit](../../VERIFY-196.md#tranche-47-checks).

## Tranche 48 drafts

The new declarations are in `HasseJump.Clique.Slots.Syntax.Shortcut`. A `Source` contains the palette bound $k$, the number of vertices $n$ and a named postorder tape. The correctness proofs assume `Valid t`, comprising term validity, full vertex support and no nonempty directed cycle. All runtime claims use the original numerical request. The common factor is $p=3k4^k$.

| Source | Role |
|---|---|
| [OrientTape](../MathProofs/HasseJump/OrientTape.lean), [OrientBlocks](../MathProofs/HasseJump/OrientBlocks.lean), [OrientSpace](../MathProofs/HasseJump/OrientSpace.lean), [OrientTime](../MathProofs/HasseJump/OrientTime.lean) | `Orientation.writeBlock` passes a fixed environment, stack and marked node to a local generator. `blocks_size` bounds prefixes and `pts_blocks` charges the whole fold. The old orientation is one instance. |
| [DagArcs](../MathProofs/HasseJump/DagArcs.lean), [DagOrder](../MathProofs/HasseJump/DagOrder.lean) | `scan_arcs` reads link rectangles in the current frame. `matrix_rel` identifies strict paths and `acyclic_iff` tests the diagonal. `pts_matrix` and `pts_acyclic` require no order supplied by the caller. |
| [DagPalette](../MathProofs/HasseJump/DagPalette.lean), [DagFaces](../MathProofs/HasseJump/DagFaces.lean), [DagFaceCost](../MathProofs/HasseJump/DagFaceCost.lean) | `index_injective` packs the base colour, two masks and bank below $p$. `contacts_eq` restricts endpoints to the cut while allowing paths outside it. `readBits_eq` justifies the cap used by `pts_readBits`. |
| [DagOccupied](../MathProofs/HasseJump/DagOccupied.lean), [DagRouting](../MathProofs/HasseJump/DagRouting.lean), [DagCross](../MathProofs/HasseJump/DagCross.lean) | `occupied_eq` restores vertex order before keeping last occurrences. `assign_code` uses stability and [the idempotent stage](../MathProofs/HasseJump/DagBanks.lean) to move classes via the spare bank. `connect_code` puts cross covers in the specified tape order. |
| [DagTape](../MathProofs/HasseJump/DagTape.lean), [DagTranslation](../MathProofs/HasseJump/DagTranslation.lean) | `scan_term` works in any previous stack and output context. `translate_eq` identifies the tape with the numbered `Dag.assemble`. `translated` gives the covers and `translate_length` bounds the length by $L(1+\min\{n,p\})^2$. |
| [DagMoveCost](../MathProofs/HasseJump/DagMoveCost.lean), [DagEmitCost](../MathProofs/HasseJump/DagEmitCost.lean), [DagTime](../MathProofs/HasseJump/DagTime.lean) | `pts_prepare` includes both passes given a unary mask limit. `power_time` generates that limit, so `translate_time` bounds time and encoded output by a polynomial in $s+4^k$. `power_allowance` absorbs the power in the query cost. |
| [DagQueries](../MathProofs/HasseJump/DagQueries.lean), [DagInvariance](../MathProofs/HasseJump/DagInvariance.lean) | `report_eq` gives the histogram and jump number. `conditioned_eq`, `rank_seek` and `seek_rank` handle prefix counts and indices by size. `first_correct` returns an optimal list at zero. `vertices_correct` reads back a valid optimal index from the actual bumps. `same_walk` and `same_list` compare inputs with the same numbered path order. `rank_actual` and `rerank` recover the index with a second tape. |
| [DagQueryTime](../MathProofs/HasseJump/DagQueryTime.lean) | `dag_fpt` combines five time bounds in each cost model. For request size $s$ the report is polynomial in $s+g(p)$ and the four other operations in $s+g(p+2)$, where $g(r)=(2r+1)^{2r}2^{2r}+(4r+1)^{4r}$. |

The diagonal test assumes the syntax and listing are valid. The index enumerates required subsets with one realizing list per maximum set. The semantic specifications use classical choices. See the [finite replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-48-replay) and the [pending audit](../../VERIFY-196.md#tranche-48-checks).

## Tranche 49 drafts

The new source problem is `HasseJump.Thin.Grid.answer`. A grid contains $m$ sets, each described by one optional column in each of $q$ rows. A hitting word chooses one column per row and agrees with a present cell of each set. The source size measure is $q+m$. Write $s=q+m+1$ and use $n,a$ for the source digraph's vertex and arc counts. The target has $N=2n+4a$ vertices and $L$ named instructions.

| Source | Role |
|---|---|
| [ThinInputData](../MathProofs/HasseJump/ThinInputData.lean) | `Grid.raw_injective` and `input_size` charge both unary dimensions and the rectangular table. `read_column` supplies the fallback for absent cells. `present_iff` tests a positive digit. |
| [ThinInput](../MathProofs/HasseJump/ThinInput.lean), [ThinInputCost](../MathProofs/HasseJump/ThinInputCost.lean) | `labels` numbers the rows, marks and local pairs. `arc_iff` identifies both directions of each edge test. `scan_eq` fixes the order of the arcs used by `pts_build`. |
| [SixCycleCode](../MathProofs/HasseJump/SixCycleCode.lean), [SixCycleLayoutCode](../MathProofs/HasseJump/SixCycleLayoutCode.lean), [ThinLayout](../MathProofs/HasseJump/ThinLayout.lean) | `Instance.edge_at` recovers the endpoints of the numbered arc. `startCode_eq` and `colourCode_eq` compute the interval start and colour of each copy. `Grid.ink_injective` separates the retired colour, two copies of each live name and four private colours. |
| [LinearTape](../MathProofs/HasseJump/LinearTape.lean), [LinearTapeCost](../MathProofs/HasseJump/LinearTapeCost.lean) | `Clique.Sweep.tape_eq` identifies the tape with the encoded interval sweep. `pts_queue` implements stable sorting by successive partitions. `pts_tape` includes the reverse traversal, position tests and contact scans. |
| [ThinQuery](../MathProofs/HasseJump/ThinQuery.lean), [ThinQueryCost](../MathProofs/HasseJump/ThinQueryCost.lean) | `Grid.program_presents` uses the same linear expression for directed covers and undirected adjacency. `program_length` gives $L\le(N+1)^2$. `pts_query` charges the order matrix, $8q+7$ colours and the tape. The term witnessing the promise is absent from the code. |
| [ThinProjection](../MathProofs/HasseJump/ThinProjection.lean), [ThinWord](../MathProofs/HasseJump/ThinWord.lean) | `maximum_eq` transports the maximum induced DAG size. `testValue_eq` checks $J+1+(2q+1+2m)=2n+2a$. `leftOver_optimal` reads the surviving original diagonals. `recover_word` takes the least demand per row with a fallback to the row index. `testOrder_eq` handles any optimal list. |
| [ThinReadCost](../MathProofs/HasseJump/ThinReadCost.lean), [ThinMachine](../MathProofs/HasseJump/ThinMachine.lean) | `Grid.vertices_le` and `volume_le` give $N+1\le7s^4$ and $N+L+1\le98s^8$. `coded_size` covers the full code. `runs_read` charges retaining the input, constructing the query and decoding a reply of code size at most $(N+1)^2$. `runs_value`, `runs_order` and `runs_word` each pay the solver's running time once. |
| [ThinBounds](../MathProofs/HasseJump/ThinBounds.lean), [ThinTime](../MathProofs/HasseJump/ThinTime.lean) | `Thin.call_bound` uses three applications of `peak` to handle arbitrary parameter factors. `fast_of_value` and `fast_of_order` transfer the time bound for any parameter at most $8q+7$ on the constructed inputs. `Thin.binary_lower` specializes to the supplied palette and to both $N+L$ and full code size. |
| [ThinDirected](../MathProofs/HasseJump/ThinDirected.lean), [ThinDirectedTime](../MathProofs/HasseJump/ThinDirectedTime.lean) | `Thin.Directed.data_injective` uses the strict path matrix of the tape. `pts_mk` drops the supplied matrix and `pts_problem` restores it. `report_value` and `first_optimal` connect the earlier DAG algorithms to this promise. `Directed.binary_lower` gives both exclusions on the code consisting only of the palette, vertex count and directed tape. |

Both lower bounds assume `¬ SixCycle.BinaryTime M Grid.answer Grid.size Grid.q` for the same cost model. They concern height at most two and valid named linear expressions. An undirected query still includes the order. The passage from ETH to the source premise is external. See the [finite replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-49-replay) and [pending audit](../../VERIFY-196.md#tranche-49-checks).

## Tranche 50 drafts

**G1.** For an order on $n$ vertices, let $w$ be Hasse treewidth. The function `Frontier.Transfer.Traversal.decompose` returns a guess $t$, a measured width $b$ and a postorder list of pairs consisting of a leaf bit and a vertex list. The draft gives $t\le w\le b\le5(t+1)$. The cost includes searching for $t$. Computing $w$ exactly in that time remains open.

| Files in HasseJump | Proposed results |
|---|---|
| [ScheduleRegions](../MathProofs/HasseJump/ScheduleRegions.lean), [RankAutomatic](../MathProofs/HasseJump/RankAutomatic.lean) | `accepted_regions` records the two child regions, overlaps, boundaries and edge coverage during one induction. `Sheets.sound_of_regions` specializes this to signed counting. |
| [BagTree](../MathProofs/HasseJump/BagTree.lean), [BagCoverage](../MathProofs/HasseJump/BagCoverage.lean), [BagForest](../MathProofs/HasseJump/BagForest.lean) | `Schedule.bags` drops routing data. `Home` specifies the highest occurrence of a vertex and all intervening occurrences. `coverage` and `Valid.treewidth` turn the prefix order on positions into a forest witnessing the measured bound. |
| [BagTape](../MathProofs/HasseJump/BagTape.lean), [BagOutput](../MathProofs/HasseJump/BagOutput.lean) | `record_postorder` identifies the projection of the numerical journal. `read_write` recovers both children in order. `read_iff` also excludes every malformed tree shape. `decompose_bounds` uses the maximum bag length minus one, truncated at zero, and at most $2n+1$ records. |
| [BagOutputCost](../MathProofs/HasseJump/BagOutputCost.lean), [BagOutputSize](../MathProofs/HasseJump/BagOutputSize.lean) | `decompose_time` bounds all steps by $C((Q(5(w+1)+2)+1)(n+1))^E$ where $Q(i)=(i+4)^{2i+4}$. `decompose_size` bounds the whole code by $(2n+1)(n^2+n+4)+4n+6$. `decompose_spec` states validity and decoding without exposing the internal schedule. |

**G4.** Assume `¬ SixCycle.BinaryTime M Thin.Grid.answer Thin.Grid.size Thin.Grid.q`. For $q$ rows and $m$ sets, write $n=2q+1+2mq$ and $a$ for the vertex and arc counts of the feedback instance. The height-two order has $N=2n+4a$ vertices.

| Files in HasseJump | Proposed results |
|---|---|
| [ThinMachine](../MathProofs/HasseJump/ThinMachine.lean), [ThinTime](../MathProofs/HasseJump/ThinTime.lean) | `runs_call` charges one solver call and polynomial work before and after it. `runs_value_on` and `runs_order_on` require only the correct reply for the numbered order. `fast_of_call` handles any target parameter at most $8q+7$ on these inputs. |
| [ThinProjection](../MathProofs/HasseJump/ThinProjection.lean), [ThinFeedback](../MathProofs/HasseJump/ThinFeedback.lean) | `source_path_bound` gives width $4q$ and `target_width` bounds Hasse treewidth by $8q+1$. `testFeedback_eq` tests $d+2q+1+2m=n$ for a feedback number $d$. `feedback_lower` derives both feedback exclusions, including the premise of `SixCycle.binary_lower`. |
| [Intervals](../MathProofs/HasseJump/Intervals.lean), [PathBags](../MathProofs/HasseJump/PathBags.lean), [PathBagsCost](../MathProofs/HasseJump/PathBagsCost.lean) | `path_of_bags` stops at any time after all starts. `emit_eq` and `Valid.path` relate numerical rows to a decomposition at their measured width. `pts_emit` charges all times through the last start, including repeated rows. |
| [SixCycleLayoutCode](../MathProofs/HasseJump/SixCycleLayoutCode.lean), [ThinQueryCost](../MathProofs/HasseJump/ThinQueryCost.lean), [ThinPathBags](../MathProofs/HasseJump/ThinPathBags.lean), [ThinPathCost](../MathProofs/HasseJump/ThinPathCost.lean) | `stopCode_eq` reuses the start of each private vertex. `bags_valid`, `bags_width` and `bags_length` give a valid path of width at most $8q+5$ with at most $(m+1)(a+1)$ rows. `pts_withPath` and `path_size` cover the whole order and bag code. |
| [ThinWidthTime](../MathProofs/HasseJump/ThinWidthTime.lean) | `plain_lower` covers the order alone at actual treewidth and pathwidth. `supplied_lower` covers the full path input at either actual width or the measured width of this path. Each excludes fast value computation and fast optimal list recovery. `common_lower` combines the feedback, order, supplied path and linear expression consequences. |

Both drafts await the [audit](../../VERIFY-196.md#tranche-50-checks) on bakkie. Deriving the common premise from ETH remains open. The [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-50-replays) exercise the two bag formats and the zero-row cases.

## Tranche 51 drafts

**G2.** The parameter in the first two rows is the minimum undirected feedback vertex number. The remaining rows use the size $K$ of the supplied anchor set.

| Files in HasseJump | Proposed results |
|---|---|
| [ForestLift](../MathProofs/HasseJump/ForestLift.lean), [StarLift](../MathProofs/HasseJump/StarLift.lean) | `forest_pairs_iff` handles arbitrary residual forests. The forward direction projects to a leaf. The reverse direction keeps the copies used by surviving lifted edges. `ForestAfter.project_pairs` allows a deletion set hitting just one copy. The old star argument now uses `StarDeletion.forest` and the general lift. |
| [Modulator](../MathProofs/HasseJump/Modulator.lean), [PairFeedback](../MathProofs/HasseJump/PairFeedback.lean) | `coded_forest_iff` works for any index list, with repetitions ignored as in `deletionSet`. `feedback_liftCode` bounds the new minimum between the old minimum and twice that minimum. |
| [StarRadius](../MathProofs/HasseJump/StarRadius.lean), [StarWidth](../MathProofs/HasseJump/StarWidth.lean), [StarPath](../MathProofs/HasseJump/StarPath.lean) | `coded_four` uses one orientation per star. `StarDeletion.depth` orders anchors above centres and leaves. `StarDeletion.path` reserves one block per centre. `lifted_widths` gives treedepth $2K+4$ and both widths $2K+3$ as upper bounds, regardless of orientation. |
| [StrictPath](../MathProofs/HasseJump/StrictPath.lean), [DagReach](../MathProofs/HasseJump/DagReach.lean), [DagOrder](../MathProofs/HasseJump/DagOrder.lean) | `StrictPath.matrix_rel` and `pts_matrix` give strict reachability from a numbered edge test. The DAG expression decoder and the anchor query share this scan and its cost. |
| [AnchorOrder](../MathProofs/HasseJump/AnchorOrder.lean), [AnchorStars](../MathProofs/HasseJump/AnchorStars.lean) | `reach` identifies the order matrix. `residual` characterizes every nonanchor cover by the private predecessor's owner. `valid` and `uniform` certify the prefix and the orientation. |
| [AnchorQuery](../MathProofs/HasseJump/AnchorQuery.lean), [AnchorCount](../MathProofs/HasseJump/AnchorCount.lean) | `query_spec` gathers the structural bounds, optimum and forced pairs. `numberings_count` identifies the list count with the cardinality of the bijections monotone on the reflexive transitive closure of an acyclic generator. |
| [AnchorPadding](../MathProofs/HasseJump/AnchorPadding.lean), [AnchorCost](../MathProofs/HasseJump/AnchorCost.lean) | `padding_eq`, `dummy_count` and `private_count` give the multiplicities. `pts_build`, `build_count` and `build_param` start from the item list and three unary numbers. The parameter is $2K$. |
| [AnchorSize](../MathProofs/HasseJump/AnchorSize.lean) | `raw_size` counts every label. `prefix_size` telescopes the dummy counts. For $K>0$, positive sizes and $p\ge T+1+\sum_e d_e$, `build_size` gives $N+2T=2(Kp+S)$, where $S$ is the total size of items with destination at least $K$. |

The cost proof starts from one numbered item list. The [separate branch](https://github.com/derekblair/math-proofs/pull/194) uses a dependent label type for roots, predecessors, dummies and anchors. An explicit equivalence with that type, graph-to-item generation and the other arithmetic and time bounds remain outside the draft. See the [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-51-replays) and [handoff](../../VERIFY-196.md#tranche-51).

## Tranche 52 drafts

**G2, UNVERIFIED.** In `HasseJump.AnchorOrder`, $K$ counts anchors, $k$ counts queries and $D$ is the prime threshold. A finite item type $E$ carries a source, an optional destination and a natural size. A supplied bijection $r:E\simeq\mathrm{Fin}(m)$ orders the records. The algorithm takes those records as input. Naming the semantic labels uses classical choices.

| Files in HasseJump | Proposed results |
|---|---|
| [AnchorFiber](../MathProofs/HasseJump/AnchorFiber.lean) | `fiber_card` counts occurrence positions for one owner. `address_bijective` works for arbitrary permutations within each owner's positions and even interleaved lists. |
| [AnchorItems](../MathProofs/HasseJump/AnchorItems.lean) | `Family.row_at`, `window_at` and `exit_iff` handle the array offsets and sink. `beta_eq` compares integer and numerical prefixes strictly below $K$. `padding_at` includes truncation. |
| [AnchorLabels](../MathProofs/HasseJump/AnchorLabels.lean) | `Family.Label` is the sum of owners and the dependent sum of their children. `fiber_size` uses the anchor pad or the private multiplicity. `labels` and `label_card` number the whole carrier. |
| [AnchorGenerator](../MathProofs/HasseJump/AnchorGenerator.lean), [AnchorTransport](../MathProofs/HasseJump/AnchorTransport.lean) | `generator_iff` assumes only forward finite exits. `numberingsEquiv` preserves every position along both maps. `lifted_count`, `lifted_size`, `lifted_param` and `independent` give the count, doubled size, $2K$ parameter and invariance under reordering items. |
| [AnchorPrimes](../MathProofs/HasseJump/AnchorPrimes.lean) | `scan_grows` applies Bertrand in each doubling interval. `scan_length` and `selected_spec` cover every $D>0$, including $k=0$. `pts_scan` uses the existing trial-division test. |
| [PowerTime](../MathProofs/HasseJump/PowerTime.lean), [DagTime](../MathProofs/HasseJump/DagTime.lean) | `power_within` charges a fixed base raised to the first coordinate. The batch uses base two and the DAG mask bound still uses four. |
| [AnchorBatch](../MathProofs/HasseJump/AnchorBatch.lean), [AnchorBatchSize](../MathProofs/HasseJump/AnchorBatchSize.lean) | `Batch.calls_time` includes all matrices and tags. `calls_fpt` uses $k$ and unary code size. `Family.packet_at` identifies each indexed call. When $k,K,T,\sum d_e\le D$ and sizes are positive, `packet_size` bounds the input code by $D(3D+6)+4D+9$. |
| [AnchorFour](../MathProofs/HasseJump/AnchorFour.lean), [AnchorReplies](../MathProofs/HasseJump/AnchorReplies.lean) | `requests_time` recodes each target with the stronger promise for free. `answers_eq` identifies the vector of prime and count pairs. `answers_fpt` charges every call assuming an FPT counter for `fours`. Its parameter is $k+K$. |

### Joint check against PR #194

These three entry files require the companion objects at [69bc78a14908](https://github.com/derekblair/math-proofs/tree/69bc78a14908875dd53dc451f8cad5d2f47aa4e8/lean/MathProofs/HasseStarForest). A separate [JumpStarAudit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) checks their declarations and the 30 imported companion modules.

1. [JumpStarOracle](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarOracle.lean) uses `IntervalStarOracleSize.Oracle` and `IntervalStarHasse.Generator` directly. `JumpStar.rename_generator` checks all five generating rules. `query_count` gives `OracleResidue.extensionCount`.
2. [JumpStarClique](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarClique.lean) uses the companion network and its natural shift. `clique_from_jumps` substitutes the lifted count and size into `CliqueNetwork.cliqueCount_reduction` at the existentially supplied primes.
3. [JumpStarBatch](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarBatch.lean) strengthens this to the concrete list. `tags` certifies the selected primes, `call_bounds` gives their sizes and diameter promise, and `clique_from_batch` applies the decoder to `Batch.answers`. The reply algorithm has parameter $k+(k^2+1)$ by `input_param`. The theorem `recover_answers` includes exact division by $k!$. The network enumeration uses `Fintype.equivFin`. The bound on the packet size alone leaves the cost of generating it open.

Tranche 52 left machine proofs for the graph input and final arithmetic to [tranche 53](#tranche-53-drafts). See the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-52-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-52-checks).

## Tranche 53 drafts

**PARTIAL and UNVERIFIED.** The library adds general bounds on natural outputs and evaluates the whole batch. The graph reduction and the decision consequences require the [pinned PR #194 library](https://github.com/derekblair/math-proofs/tree/69bc78a14908875dd53dc451f8cad5d2f47aa4e8/lean/MathProofs/HasseStarForest) in a separate audit.

### Library proofs

| Module | Proposed result |
|---|---|
| [BitTime](../MathProofs/HasseJump/BitTime.lean) | `BitPT` combines polynomial time with polynomial output bit length on ordinary coded input. The existing arithmetic law charges the square of the sum of operand lengths plus one. Reduction by a positive unary modulus recovers a unary size bound. |
| [BitFolds](../MathProofs/HasseJump/BitFolds.lean) | `prod` and `sum` bound every accumulator by the seed length plus the sum of input bit lengths and the list length. `pow` allows a variable unary exponent. `factorial` uses indices one through the unary input. |
| [AnchorArithmetic](../MathProofs/HasseJump/AnchorArithmetic.lean) | `Arithmetic.reconstruct_time` bounds the whole arithmetic computation unconditionally, including the last division. The input consists of $k,K$, the item sizes and reports $(p,n_p,A_p\bmod p)$. |
| [AnchorRemainders](../MathProofs/HasseJump/AnchorRemainders.lean), [AnchorDecoder](../MathProofs/HasseJump/AnchorDecoder.lean) | For distinct prime tags with product $P$, `join_spec` gives the range and congruences of the sum of $(P/p)^{p-1}r_p$ reduced modulo $P$. The empty sum gives zero. `decode_eq` identifies the integer computation with the prime-field decoder when $n_p!/p^K$ gives a unit. |
| [AnchorReplies](../MathProofs/HasseJump/AnchorReplies.lean), [AnchorReports](../MathProofs/HasseJump/AnchorReports.lean) | `gather` charges the list of oracle calls with polynomial processing per entry. `answer_bits` bounds the count length by $N^2+1$ on $N$ vertices. `reports_time` includes the immediate reduction and the unary size of the reports. |
| [AnchorRecovery](../MathProofs/HasseJump/AnchorRecovery.lean), [AnchorPacket](../MathProofs/HasseJump/AnchorPacket.lean) | Given an FPT counter on `fours`, `Batch.solve_time` bounds time and output bit length by polynomials in $\lvert x\rvert+2^k+f(2K)$ on every unary batch. `solve_fpt` uses $k+K$. `packet_reports` and `packet_product` allow any bijection from named items to a range. |

### Joint reduction from graph matrices

The following files extend the [three earlier joint proofs](#joint-check-against-pr-194). All use the actual companion definitions. The main library has no import from PR #194.

| Module | Proposed result |
|---|---|
| [JumpStarRecovery](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarRecovery.lean) | `read_one` matches the unit and the signed residue on the lifted query. `read_join` gives the multicoloured count from the selected primes for any item order. `solve_packet` and `solve_input` give ordinary clique counts on the original companion construction. |
| [JumpStarGraph](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarGraph.lean), [JumpStarLists](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarLists.lean) | Use vertex codes $x+1$, increasing colour pairs and both directions of each nonloop edge. `ordered` preserves the factor $k!$. `anchors` gives $K=k^2+1$. `pair_at` reads the chosen injector and `arc_list` implements the matrix convention. |
| [JumpStarNames](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarNames.lean), [JumpStarEmit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarEmit.lean) | `names` is a bijection to the six types of item arguments. `all_keys` identifies their enumeration. `emit_key` checks the source, edge, carry, left, right and selector cases. `packet_eq` includes the threshold and the shift. |
| [JumpStarCost](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCost.lean), [JumpStarReduction](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarReduction.lean) | `pts_packet` charges generation from $(k,G)$. `run_eq` includes the two small values of $k$. `clique_fpt` uses size $n$ and parameter $k$ alone. The model charges both branches. |
| [JumpStarDecision](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarDecision.lean) | `decision` swaps the inputs and tests positivity at cost at most $4(n+k+1)^2$ for the comparison. `w1_of_four` applies `w1Hard_clique` of PR #191. `w1_of_five` forgets the additional promise. `w1_tree` specializes to the tree machine. |

The [main audit](../HasseJumpAudit.lean) queues 52 additional statement checks and axiom queries. The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) adds 11 joint proof modules and 30 companion modules. The decision implication uses the existing W[1] definition. Formal #W[1] completeness of the counting source is a separate question. See the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-53-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-53-checks).

## Tranche 54 drafts

**PARTIAL and UNVERIFIED.** The library works on the existing unary batch code. The five joint files below use PR #196 together with [PR #194 at 69bc78a14908](https://github.com/derekblair/math-proofs/tree/69bc78a14908875dd53dc451f8cad5d2f47aa4e8/lean/MathProofs/HasseStarForest) in a separate check.

| Library modules | Proposed result |
|---|---|
| [AnchorWindow](../MathProofs/HasseJump/AnchorWindow.lean) | `ceiling_pow` bounds the $k$th power of the quartic endpoint by $b!2^b$ for $b=D+24k$. Applying the nondividing-prime theorem to the product of all primes found gives `ceiling_length`. The two scans have identical first $k$ entries when $D>0$. |
| [AnchorWindowCost](../MathProofs/HasseJump/AnchorWindowCost.lean) | `calls_window` preserves even the original dummy tags at $D=0$. `pts_calls` and `pts_requests` charge time and total code size in the ordinary input size. The original scan to $2^kD$ still has its earlier, larger bound. |
| [AnchorReplies](../MathProofs/HasseJump/AnchorReplies.lean), [AnchorRecovery](../MathProofs/HasseJump/AnchorRecovery.lean) | Given a counter of cost $f(a)(N+1)^e$, `allowance` now uses $\lvert x\rvert+f(2K)$. `answers_by_anchors` and `solve_by_anchors` use parameter $K$ alone, for all batches. The earlier $k+K$ statements follow by changing the parameter. |
| [AnchorReports](../MathProofs/HasseJump/AnchorReports.lean), [AnchorTranscript](../MathProofs/HasseJump/AnchorTranscript.lean) | `reduceLine_time` uses the $N^2+1$ bit bound on a genuine answer. `reduce_map` recovers the earlier list of reports. `finish_time` charges a total machine on paired questions and answers, with the time bound evaluated on correct replies. No oracle running time enters the theorem. |
| [AnchorDivisibility](../MathProofs/HasseJump/AnchorDivisibility.lean), [AnchorDivCost](../MathProofs/HasseJump/AnchorDivCost.lean) | `divFour` has size $N+p$ and deletion length as parameter. The prime proof is erased. `primeList_code` identifies the request code. `divFour_fpt` charges the extra divisibility test on the exact count at cost $O((N+p+1)^4)$. |

| Joint module | Proposed result |
|---|---|
| [JumpStarDivisor](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarDivisor.lean) | `divides_iff` cancels the unit, sign, factorial and item factors. `bit_iff` transfers that test to the lift. `detect` uses the strict product bound to detect a positive count by one negative answer. |
| [JumpStarTests](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTests.lean) | `pts_tests` emits all questions before seeing any replies. For $k\ge2$ there are $k$ queries of deletion length $2(k^2+1)$. For $k=0$ or $k=1$ with $n>0$ one empty lift at prime two gives a negative answer. For $k=1,n=0$ the empty list rejects. |
| [JumpStarTruthTable](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTruthTable.lean) | `primeReduction` inhabits the truth-table reduction type of PR #191 without an oracle premise. `w1_of_divisibility` assumes an FPT algorithm for the variable-prime question. `w1_via_bits` derives the same decision implication from an FPT exact counter. |
| [JumpStarTranscript](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTranscript.lean) | `countReduction` bounds preparation time, code size of all questions and time to compute the ordinary clique count from the replies by one polynomial in $n+k+1$. The exact procedure asks zero questions for $k<2$. |
| [JumpStarShared](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarShared.lean) | For $k\ge2$, `tests_jobs` identifies the two ordered lists after erasing the prime proofs. `test_bounds` bounds each prime by the quartic endpoint and the number of vertices by $N<2(k^2+2)p$. |

The [library audit](../HasseJumpAudit.lean) queues 37 statement checks and 37 axiom queries in the three new sections. The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) expects 16 proof files and 30 companion modules. The decision consequence concerns a variable prime. A formal classification of the counting source as #W[1]-complete remains outside these claims. See the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-54-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-54-checks).

## Tranche 55 drafts

**PARTIAL and UNVERIFIED.** The library namespace is `HasseJump.WeightedCNF`. The counting class uses bounded clause width, following [Flum and Grohe, Definition 13 and Theorem 14](https://people.csail.mit.edu/rrw/presentations/counting-k-paths.pdf#page=10). All bounds are relative to PR #191's model, whose parameter functions have no separate computability field. Weight alone is the source parameter. The width is fixed before bounding the polynomial degree.

| Library modules | Proposed result |
|---|---|
| [CountingClass](../MathProofs/HasseJump/CountingClass.lean) | `Parsimonious` pairs the existing positive decision reduction with equality of values. `SharpW1` requires such a reduction to some fixed-width weighted CNF problem. `pull_time` uses the finite sum majorant so no monotonicity of the parameter function is needed. |
| [CliqueClauses](../MathProofs/HasseJump/CliqueClauses.lean) | `toFormula_count` uses the identity on subsets. The scan skips the diagonal and omits pairs with either direction present. `cliques_mem` uses width two. |
| [ClauseDigits](../MathProofs/HasseJump/ClauseDigits.lean) | `pack_unique` forces the value at each slot place and both endpoints at each gap place. `padOK` fixes all remaining digits. `digit_ext` uses the word length bound, including base one. |
| [ClauseModels](../MathProofs/HasseJump/ClauseModels.lean) | `singleGate` leaves only one possible selection. `pack_valid` applies the imported product-of-sums test. `false_place` and `models_of_packs` put the witnesses for one false row into a single word. |
| [ClauseGraph](../MathProofs/HasseJump/ClauseGraph.lean), [ClauseBijection](../MathProofs/HasseJump/ClauseBijection.lean) | `forget_bijective` identifies true sets with their increasing listings. The graph keeps the original enumeration but isolates unpadded vertices. `read_cert` tests padding via the mandatory selector, even for no slots. `assemble_bijective` and `model_count` count unordered cliques. |
| [ClauseMatrix](../MathProofs/HasseJump/ClauseMatrix.lean), [ClauseReduction](../MathProofs/HasseJump/ClauseReduction.lean) | `matrix_data` and `pts_toClique` charge the new endpoint tests during emission. `number_count` carries the bijection across the numbering. `cliques_complete` combines membership and hardness in each model. |
| [CountingOracle](../MathProofs/HasseJump/CountingOracle.lean) | `JumpReduction` bounds the number of questions, the deletion parameter, both run times and the total code size of the questions. `precompose` charges two executions of the input reduction and the projections needed to reuse the transcript. |

The joint check against [PR #194 at 69bc78a14908](https://github.com/derekblair/math-proofs/tree/69bc78a14908875dd53dc451f8cad5d2f47aa4e8/lean/MathProofs/HasseStarForest) adds two modules.

* [JumpStarCounting](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) identifies the ordinary graph count definitionally after swapping the two fields. `Matrix.sharp_hard` assumes no counter. `sharp_of_four` and `sharp_of_five` assume an FPT exact counter with the respective promises.
* [JumpStarFormula](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarFormula.lean) gives a polynomial bound directly in the formula code size at fixed $d$. `Formula.parameters` gives exactly $r=k+1+(2k+1)^d$ queries with $2(r^2+1)$ deletions each. `Formula.correct` identifies the recovered integer with the number of weight-$k$ models.

The [library audit](../HasseJumpAudit.lean) expects 450 project modules. The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) expects 18 joint proof files and 30 companion modules. See the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-55-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-55-checks).

## Tranche 56 drafts

**G4 · PARTIAL and UNVERIFIED.** All new names lie under `HasseJump.Thin`. The proposed theorem `ThreeSAT.lower` takes the 3-SAT hypothesis in the same cost model as its conclusions. It covers directed feedback vertex number, both height-two jump tasks at treewidth and pathwidth, all three parameter choices for a supplied path, and linear expressions including a directed tape without a matrix. It uses no hypothesis on a graph problem.

| Modules | Proposed result |
|---|---|
| [ThinBoolean](../MathProofs/HasseJump/ThinBoolean.lean), [ThinBooleanETH](../MathProofs/HasseJump/ThinBooleanETH.lean) | `ThreeSAT.Models` uses a Boolean function on the declared variables. `models_iff` proves agreement with the total list problem. `code_bound` bounds the code size plus one by $20(n+m+1)^2$. `machine_eth` transfers the ETH premise from legal inputs. |
| [ThinPalette](../MathProofs/HasseJump/ThinPalette.lean), [ThinProfiles](../MathProofs/HasseJump/ThinProfiles.lean) | `Palette.hits_iff` recovers the permutation forced by the first $q$ sets. `encode_sorted` stores one cut per threshold, with $q$ as sentinel. `possible_iff` covers the full range of cut words, including repeated values and unordered cuts. |
| [ThinCopies](../MathProofs/HasseJump/ThinCopies.lean), [ThinSAT](../MathProofs/HasseJump/ThinSAT.lean) | `copies_agree` specializes one implication to the actual word at position zero of each block. `SAT.emit` packs the bits and `SAT.recover` reads them back. Each test requests at most one column per value. |
| [ThinBlocks](../MathProofs/HasseJump/ThinBlocks.lean), [ThinDigitCost](../MathProofs/HasseJump/ThinDigitCost.lean) | `bits_spec` identifies the first $b$ with $n<b4^b$. `batch_correct` identifies the disjunction with satisfiability. `pts_shift` uses repeated division. `pts_blockPower` uses $b4^b\le8(n+1)$ to pay for the selected powers. |
| [ThinSATCost](../MathProofs/HasseJump/ThinSATCost.lean), [ThinProfileCost](../MathProofs/HasseJump/ThinProfileCost.lean) | `pts_matrix` generates the tests. `table_eq` includes the absent-cell convention and `pts_job` charges writing one grid given the unary cut index. |
| [ThinBatchCost](../MathProofs/HasseJump/ThinBatchCost.lean), [ThinBatchTime](../MathProofs/HasseJump/ThinBatchTime.lean) | `batch_time` pays for the power, range, scans and total code size in terms of $B+S$ for $B$ calls and input code size $S$. `run_batch` charges every call and takes the disjunction. |
| [ThinSublinear](../MathProofs/HasseJump/ThinSublinear.lean), [ThinETH](../MathProofs/HasseJump/ThinETH.lean) | For $q=3\cdot4^b$ the factor $e(q)=o(q\log q)$ in the exponent is $o(n)$. The number of calls is $B=(q+1)^{3\cdot2^b-1}\le2^{12b2^b}$. `profile_sublinear` absorbs any fixed power of $B$. `sat_of_thin` combines both costs, and `thin_lower` supplies the premise of the existing [width transfer](../MathProofs/HasseJump/ThinWidthTime.lean). |

The [audit](../HasseJumpAudit.lean) expects 464 project modules and adds 105 statement checks with axiom queries, three examples and one numerical check. This G4 argument uses the library alone. The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) still covers G2 with PR #194. See the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-56-replays) and [handoff](../../VERIFY-196.md#tranche-56-checks).

## Tranche 57 drafts

**G4 · PARTIAL and UNVERIFIED.** In `HasseJump.Clique.Verifier`, the proposed `Script.pass_realized` reads just one annotated expression. The vertex set consists of its leaf positions. The theorem asks whether the guards pass, all slots close, and a common permutation respects the presentation and realizes each selected pair as a bump. It covers the empty graph. Cycles fail even when the selection is empty.

| Modules | Proposed result |
|---|---|
| [AnnotationCuts](../MathProofs/HasseJump/AnnotationCuts.lean) | `sound_iff` uses the full presentation plus the reversed selected arcs. For an unselected cover, the head must have no return path to the tail. Counting predecessors yields the required labels. |
| [AnnotationBase](../MathProofs/HasseJump/AnnotationBase.lean), [AnnotationLayers](../MathProofs/HasseJump/AnnotationLayers.lean) | `base_join` and `base_rewrite` update occupancy, multiplicity and both arc relations. `Transitions.layer` adds a set of possible inner states. `finite_state` covers four nested layers at a fixed finite palette. |
| [AnnotationPoints](../MathProofs/HasseJump/AnnotationPoints.lean), [AnnotationReach](../MathProofs/HasseJump/AnnotationReach.lean) | `allPoints_iff` ranges over singletons by two occupancy tests. `reaches_iff` and `reverse_iff` read the two path relations by testing cuts. Repeated states require only one test. |
| [AnnotationPairs](../MathProofs/HasseJump/AnnotationPairs.lean), [AnnotationRoot](../MathProofs/HasseJump/AnnotationRoot.lean) | `checkPair_iff` includes the third vertex for degrees and intermediates. `accept_sound` reads acyclicity and the closed-set criterion without a promise. `accept_iff` specializes to a reachability order. |
| [AnnotationPorts](../MathProofs/HasseJump/AnnotationPorts.lean) | `splice_ok` tags both palettes, inserts cross pairs and clears consumed flags. `guard_iff` rejects matrix entries without endpoints. Under child capacity, `guard_unique` identifies one pair per entry. Competition between entries is checked by the root degrees. |
| [AnnotationScript](../MathProofs/HasseJump/AnnotationScript.lean), [AnnotationRealized](../MathProofs/HasseJump/AnnotationRealized.lean) | `Script.finite_report` adds a local validity bit. `Script.run_spec` identifies the computed report. `Script.pass_iff` uses a specified reachability order. `Script.pass_realized` eliminates this premise using a dense position map, with extra bumps allowed. |

The syntax uses anonymous disjoint sums, arbitrary relabellings and insertions by old label. The construction still needs an executable implementation, the connection to the [named annotation questions](../MathProofs/HasseJump/CliqueAnnotation.lean) and a costed count in that order. The [audit](../HasseJumpAudit.lean) expects 474 project modules. It adds 103 statement and axiom queries for the ten modules, plus four examples. The repaired pair-length lemma has its own two queries. See the [finite tests](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-57-replays) and [handoff](../../VERIFY-196.md#tranche-57-checks).

## Tranche 58 drafts

**G4 · PARTIAL and UNVERIFIED.** All new modules are under `HasseJump.Clique.Verifier`. The input is a named directed term and a list of labels. The correctness statements assume a valid presentation of a DAG and its reachability order. Neither the selection nor the order is an input to the report counter.

| Modules | Proposed result |
|---|---|
| [AnnotationNames](../MathProofs/HasseJump/AnnotationNames.lean), [AnnotationTransport](../MathProofs/HasseJump/AnnotationTransport.lean) | `Spells` associates a word and a script with the named term. `Spells.named` traces the presentation arcs and labels. `view_equiv` transports all four layers along a bijection. |
| [AnnotationBoundary](../MathProofs/HasseJump/AnnotationBoundary.lean), [AnnotationFlags](../MathProofs/HasseJump/AnnotationFlags.lean), [AnnotationPanels](../MathProofs/HasseJump/AnnotationPanels.lean) | `boundary_fork` moves the flag invariant both ways. Every crossing forces an old slot. `recorded_iff` recovers both Boolean matrices, and `join_inside` constructs the selected relation at a fork. |
| [AnnotationRead](../MathProofs/HasseJump/AnnotationRead.lean), [AnnotationWrite](../MathProofs/HasseJump/AnnotationWrite.lean), [AnnotationWords](../MathProofs/HasseJump/AnnotationWords.lean) | `accepted_iff` gives equality with the image of all feasible selections under the named questions. `accepted_unique` needs every label in the list. A repeated label repeats a bit. |
| [AnnotationTails](../MathProofs/HasseJump/AnnotationTails.lean) | `Spells.tails_inside` counts selected tails in the current support, including tails whose slots have been consumed. The root count is `cardRel`. |
| [AnnotationBins](../MathProofs/HasseJump/AnnotationBins.lean), [AnnotationBlocks](../MathProofs/HasseJump/AnnotationBlocks.lean) | `Bins.eval_push` groups collisions by addition. `Block.Correct.prod` multiplies independent choices, dropping the left width before the right query. The root checks the length of the requested prefix. |
| [AnnotationLocal](../MathProofs/HasseJump/AnnotationLocal.lean), [AnnotationTable](../MathProofs/HasseJump/AnnotationTable.lean), [AnnotationCount](../MathProofs/HasseJump/AnnotationCount.lean) | `Counter.table_correct` compares a query against the full set of words. `Counter.entry_mem` and `Counter.mem_entry` link this set to parses. `Counter.count_eq` identifies the result with the number of distinct feasible selections of size $j$ extending the prefix. |
| [AnnotationSize](../MathProofs/HasseJump/AnnotationSize.lean), [AnnotationBounds](../MathProofs/HasseJump/AnnotationBounds.lean) | `Script.card_report` and `card_tagged` count full types, including unreachable values. `Counter.keys_bound` allows one key per report and size up to the support cardinality. `Counter.count_bound` gives $2n+1$ bits for the final answer. |
| [AnnotationIndex](../MathProofs/HasseJump/AnnotationIndex.lean), [AnnotationMass](../MathProofs/HasseJump/AnnotationMass.lean) | `Counter.inverse` gives both binary walks in the order of [CliqueAnnotation](../MathProofs/HasseJump/CliqueAnnotation.lean). `Block.Correct.mass` bounds all intermediate multiplicities together by $2^d$ for $d$ questions. `Counter.best_eq` reads the maximum bump count from the empty-prefix histogram. |

The [SlotBinary](../MathProofs/HasseJump/SlotBinary.lean) digit lemma is now public for reuse. Its statement and proof are unchanged. The [audit](../HasseJumpAudit.lean) expects 492 project modules and adds 110 statement and axiom queries and six examples. The [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-58-replays) include an accepted row of multiplicity two. The [handoff](../../VERIFY-196.md#tranche-58-checks) separates these tests from the pending Lean checks. Compiling the proposition-valued transitions and charging the grouped tables in the machine model remain open.

## Tranche 59 drafts

**G4 · PARTIAL and UNVERIFIED.** In `HasseJump.Clique.Verifier.Sparse`, a finite label enumeration and decidable equality suffice for the data operations. Correctness of the counting and indexing results assumes a valid term presenting a DAG, its strict reachability order and a palette list covering the label type. The check on one annotated input also handles cycles.

| Modules | Proposed result |
|---|---|
| [AnnotationRaw](../MathProofs/HasseJump/AnnotationRaw.lean) | `Raw.read_mix` and `Raw.read_remap` interpret occupied colours, pairs from distinct vertices and both arc projections as the base predicate tests. A pair of distinct vertices may have equal colours. |
| [AnnotationSparseLayer](../MathProofs/HasseJump/AnnotationSparseLayer.lean), [AnnotationSparseProof](../MathProofs/HasseJump/AnnotationSparseProof.lean) | `Ops.lift` takes finite images and products. `Correct.lift` relates Boolean markings to proposition-valued extensions. `engine_correct` iterates the construction four times. |
| [AnnotationSparseTests](../MathProofs/HasseJump/AnnotationSparseTests.lean), [AnnotationSparseCuts](../MathProofs/HasseJump/AnnotationSparseCuts.lean), [AnnotationSparseRoot](../MathProofs/HasseJump/AnnotationSparseRoot.lean) | `points_iff`, `path_iff` and `acceptBit_iff` reduce the root test to searches among the retained finite witnesses. |
| [AnnotationSparseGuards](../MathProofs/HasseJump/AnnotationSparseGuards.lean), [AnnotationSparseSplice](../MathProofs/HasseJump/AnnotationSparseSplice.lean), [AnnotationSparseReport](../MathProofs/HasseJump/AnnotationSparseReport.lean), [AnnotationSparseRun](../MathProofs/HasseJump/AnnotationSparseRun.lean) | `read_connect` and `read_combine` account for both matrices, consumed flags and the validity bit. `Input.check_iff` identifies acceptance with local legality, closed slots and a common realizing permutation. |
| [AnnotationLedger](../MathProofs/HasseJump/AnnotationLedger.lean), [AnnotationLedgerBlock](../MathProofs/HasseJump/AnnotationLedgerBlock.lean) | `Ledger` stores one positive integer per key. A temporary tag records the input alongside its output key. `Ledger.Matches` compares sums against every function of a decoded key. `Ledger.Matches.stored` uses positivity to recover membership in the semantic table. |
| [AnnotationSparseTable](../MathProofs/HasseJump/AnnotationSparseTable.lean), [AnnotationSparseCount](../MathProofs/HasseJump/AnnotationSparseCount.lean) | `table_matches` composes the comparisons over a term. `count_eq` counts the named feasible family and `mass` bounds the sum of stored weights by $2^d$ for $d$ questions. |
| [AnnotationSparseHistogram](../MathProofs/HasseJump/AnnotationSparseHistogram.lean), [AnnotationSparseIndex](../MathProofs/HasseJump/AnnotationSparseIndex.lean) | `histogram_eq` reads every column from the same root table. The failure key is `none`, distinct from size zero. `histogram_mass` accounts for every weight and `column_overlong` gives zero in every numerical column even without the DAG promise. `best_eq` uses one empty-prefix histogram. `inverse` gives binary rank and recovery. |
| [AnnotationSparseSize](../MathProofs/HasseJump/AnnotationSparseSize.lean), [AnnotationSparseFork](../MathProofs/HasseJump/AnnotationSparseFork.lean), [AnnotationSparseTrials](../MathProofs/HasseJump/AnnotationSparseTrials.lean) | `card_report` counts the full physical type. `keys_bound` and `fork_bound` bound stored rows and inputs to the final map at a fork. For $s$ nodes, $n$ vertices and $k$ labels, `trials_bound` gives $C(k)s(n+1)$ initial choices and transition inputs. It excludes finite-set operations, arithmetic and the root query. |

The [audit](../HasseJumpAudit.lean) expects 511 project modules. It adds 157 statement and axiom queries, five examples and one execution block. Three earlier helper lemmas now omit unused section instances. The [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-59-replays) include two distinct indices in a merged row. The [handoff](../../VERIFY-196.md#tranche-59-checks) records the remaining verification. A machine bound for these tables, expression finding and fast arbitrary-weight queries on expressions remain open.

## Tranche 60 drafts

**G1 · PARTIAL and UNVERIFIED.** The input is the coded order. The paired output contains the jump count and a numerical extension, then the first successful guess, the measured width and a postorder tape. The bag and list tests also take arbitrary numerical data. The three widths can differ, and the list test can accept a feasible extension with too many jumps.

| Modules | Proposed result |
|---|---|
| [BagDecode](../MathProofs/HasseJump/BagDecode.lean) | In `Frontier.BagTree`, `indices_iff` and `restore_iff` reject every out-of-range entry. `readFin_iff` characterizes decoding by equality with the written tape. `write_injective` gives uniqueness even with repeated bags and empty leaves. |
| [BagCheck](../MathProofs/HasseJump/BagCheck.lean), [BagCertificate](../MathProofs/HasseJump/BagCertificate.lean) | `homeBit_iff` tests the prefixes of each occurrence down from a highest occurrence. `validBit_iff` includes distinct entries within each row, vertex and edge coverage and running intersection. `checkAt_width` identifies the least passing allowance for this tape. `checkTape_iff` requires that precise value in the width field. |
| [BagReportCheck](../MathProofs/HasseJump/BagReportCheck.lean) | In `Frontier.Transfer.Traversal`, `firstBit_iff` uses the numerical probes without assuming monotonicity. `reportBit_iff` additionally requires a valid tape, $t\le b\le 5(t+1)$ and at most $2n+1$ records. `reportBit_bounds` gives $t\le w\le b$ and `width_of_match` gives equality when $t=b$. `decompose_checked` covers the producer. |
| [JumpWitnessCheck](../MathProofs/HasseJump/JumpWitnessCheck.lean) | `witnessBit_iff` checks the list and its own count. `witnessBit_lower` bounds this count below by the solver value. `optimal_witness_iff` accepts any tied optimum when the values agree. |
| [SolutionCheck](../MathProofs/HasseJump/SolutionCheck.lean), [SolutionCost](../MathProofs/HasseJump/SolutionCost.lean) | `solution_spec` identifies the decoded tree, the minimum-jump extension and its actual jump count. `solutionBit_size` bounds every passing message by $(2n+1)(n^2+n+4)+n^2+6n+10$ code nodes. `solution_bound` charges two searches and two outputs at the original width dependence. |
| [WitnessRows](../MathProofs/HasseJump/WitnessRows.lean), [WitnessRowsCost](../MathProofs/HasseJump/WitnessRowsCost.lean) | `WitnessRows.inspectList_eq` implements the list test using bounded lookups and the adjacent-row scan. `pts_witnessBit` gives polynomial time and output size in every cost model even on malformed lists. |
| [SolutionReview](../MathProofs/HasseJump/SolutionReview.lean) | `review_time` charges a paired run and a polynomial pass over the input and output. `optimalBit_time` covers the optimality test. `firstBit_time` charges comparison with the computed guess, avoiding a search up to an arbitrary claim. Both use actual Hasse treewidth and the size of the received input. |

At tranche 60 the machine cost of checking an arbitrary bag tape and exact treewidth determination in the proposed time remained open. The [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-60-replays) include both list checks and an independent connectivity test. The [focused G1 audit](../HasseJumpSolutionAudit.lean) expects 154 project imports. The [full audit](../HasseJumpAudit.lean) expects 521 and adds statement and axiom queries for 78 new public names plus two earlier helpers.

**G2 · PARTIAL and UNVERIFIED.** The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) now checks its 118 local dependencies as well as the 30 companion modules and 18 joint proofs. It restates formula recovery and names the parameter and time statements at the root. Both focused sweeps cover private and generated declarations of their project imports. See the [handoff](../../VERIFY-196.md#tranche-60-checks) for the pin and the three pending kernel replays.

## Tranche 61 drafts

**G1 · PARTIAL and UNVERIFIED.** The draft separates checking a tape with a width allowance, checking the exact width field and checking a complete message with a first-success claim. The first two have polynomial cost. The third can also return an optimality bit in the proposed time at actual Hasse treewidth. The construction of minimum-width witnesses is existential.

| Modules | Proposed result |
|---|---|
| [BagFold](../MathProofs/HasseJump/BagFold.lean), [BagFoldCost](../MathProofs/HasseJump/BagFoldCost.lean) | In `Frontier.BagTree`, `singleRoot_iff` recognizes exactly the structural tapes. Underflow persists. `pts_reduceTape` charges the stack fold given polynomial operations and a constant bound on each summary. |
| [BagSignal](../MathProofs/HasseJump/BagSignal.lean), [BagScan](../MathProofs/HasseJump/BagScan.lean), [BagScanCost](../MathProofs/HasseJump/BagScanCost.lean) | For one vertex track root membership, presence anywhere and connectivity allowing absence. `connected_iff` links the last two bits to a highest occurrence and every intervening prefix. `scan_write` and `allConnected_iff` interpret the numerical checks on the typed tree. `scan_size` gives at most $9m+4$ code nodes for the stack after $m$ records. |
| [BagRows](../MathProofs/HasseJump/BagRows.lean), [BagRowsCost](../MathProofs/HasseJump/BagRowsCost.lean) | `inRange` checks all entries. `cleanRows` uses the earlier index-pair test within each bag. `covered` looks for an occurrence of both ends of every undirected Hasse edge, including edges covered only in internal bags. |
| [BagInspect](../MathProofs/HasseJump/BagInspect.lean), [BagInspectCost](../MathProofs/HasseJump/BagInspectCost.lean) | `shape_range_iff` and `inspect_iff` give a typed tree with the required properties. `pts_within` covers allowances. `inspectWidth_eq` and `Transfer.Traversal.pts_bagsBit` give polynomial cost for the earlier exact-field test by computing the same Boolean answer. No input promise on the tape is needed. |
| [SolutionVerdict](../MathProofs/HasseJump/SolutionVerdict.lean), [SolutionVerdictCost](../MathProofs/HasseJump/SolutionVerdictCost.lean) | In `Frontier.Transfer.Traversal`, `matchReport_eq` compares against the reference guess. `verdict_eq` recovers the old acceptance bit. `verdict_optimal_iff` allows every tied list. `reportBit_time`, `solutionBit_time` and `verdict_time` give $C((w+2)^{73(w+1)}(s+1))^E$ including the received data in $s$. The last returns both bits after one paired run. |
| [BagSplit](../MathProofs/HasseJump/BagSplit.lean), [BagExact](../MathProofs/HasseJump/BagExact.lean) | `Frontier.Exact.split` splits a set closed under descendants at a maximal subtree. Its two interiors have one fewer vertex in total. `binary_iff` realizes the original width allowance with an empty root, one fork per vertex and the stronger edge routing conditions. `short_iff` characterizes treewidth at most $k$ by valid trees of exactly $2n+1$ records. |
| [BagShort](../MathProofs/HasseJump/BagShort.lean), [SolutionLeast](../MathProofs/HasseJump/SolutionLeast.lean) | `pts_shortBit`, `shortBit_size` and `treewidth_le_iff` give polynomial verification, a size bound independent of the allowance and equivalence to the upper bound. `least_report_width`, `joint_attainment` and `least_pair` put the minimum jump count and true treewidth in one passing message, with the producer's first guess. |
| [BagEnlarge](../MathProofs/HasseJump/BagEnlarge.lean), [BagWidths](../MathProofs/HasseJump/BagWidths.lean) | `raise_width` inserts a vertex missing at a largest row into every bag lacking it. `bagsBit_exists` attains all widths from $w$ through $\max(n-1,0)$. By `report_widths` the guess must be the first success $t_*$ and the additional upper cutoff is $5(t_*+1)$. |

The [focused G1 audit](../HasseJumpSolutionAudit.lean) expects 171 project imports. The [full audit](../HasseJumpAudit.lean) expects 538 and adds both statement and axiom queries for the 89 new public names and the earlier `Frontier.complete`. The [finite tests](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-61-replays) compare all reachable fork inputs, forest certificates, exact elimination and larger widths. See the [handoff](../../VERIFY-196.md#tranche-61-checks). A machine bound for finding the least width in the proposed time remains open.

## Tranche 62 drafts

**G2 · PARTIAL and UNVERIFIED.** Fix a cost model. The source is the counting class `WeightedCNF.SharpW1`. Every target order has height two with the optimum and a list of distinct deletions supplied. Every optimum has the private pairs in the specified order. Deleting the listed vertices leaves a forest with component diameters at most four.

| Modules | Proposed result |
|---|---|
| [CountingOracleCost](../MathProofs/HasseJump/CountingOracleCost.lean), [JumpStarCounting](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) | For every `JumpReduction`, `answer_bits` bounds the sum of binary lengths with repetitions. Given an FPT exact counter, `reply_time`, `transcript` and `fpt` charge its use on the emitted questions and recovery from the genuine transcript. `Matrix.sharp_transcript` packages both statements for an arbitrary class member. |
| [CountingResidues](../MathProofs/HasseJump/CountingResidues.lean), [CountingResidueCost](../MathProofs/HasseJump/CountingResidueCost.lean) | The input includes a unary prime $p$. The size is the vertex count plus $p$ and the parameter is the deletion length. `residue_zero` recovers the earlier divisibility predicate. `replies_size` bounds the ordinary code of all questions with their residues by twice the question-list code. `ResiduePlan.precompose` charges both uses of a parsimonious map. `ResiduePlan.fpt` assumes an FPT residue procedure. |
| [JumpStarResidues](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarResidues.lean), [JumpStarResidueCost](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarResidueCost.lean) | `primeJobs_val` erases the proofs of primality. `unpack_returned` obtains the old report using the prime, half the vertex count and the reply. `pt_readPrimes` charges the reader on coded inputs. For matrix inputs, `residueReduction` bounds both lists and the work outside the oracle by a polynomial in the vertex count plus clique size. `sharp_residues` gives the nonadaptive reduction with a bound on the complete retained transcript. `sharp_of_residues` transfers an FPT algorithm. |

The reduction uses primes that vary across questions. Exact recovery from one fixed prime or from divisibility bits alone remains outside the claim. The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) expects 121 local imports, 30 from PR #194 and 20 joint proofs.

**G4 · PARTIAL and UNVERIFIED.** The new modules in `Clique.Verifier.Sparse` assign numerical addresses once for a named expression. The semantic statements use a covering list of labels, a presentation of a directed graph and a strict order given by reachability. The binary walks specify the order on feasible required sets through their annotations.

| Modules | Proposed result |
|---|---|
| [AnnotationLayout](../MathProofs/HasseJump/AnnotationLayout.lean), [AnnotationWires](../MathProofs/HasseJump/AnnotationWires.lean) | `Ledger.Dominated.expand` sums over the keys at the empty prefix with zeros for absent rows. `coeff_prod` drops the first block before reading the second. `Circuit.Works` tracks both signs and preservation of existing cells at any starting offset. |
| [AnnotationLiterals](../MathProofs/HasseJump/AnnotationLiterals.lean), [AnnotationCompose](../MathProofs/HasseJump/AnnotationCompose.lean), [AnnotationProgram](../MathProofs/HasseJump/AnnotationProgram.lean) | `guard_eq` compares the suffix after the offset. `Works.transfer` and `Works.cross` give fibre sums and products. `compile_works` combines all nodes. The directory in `prepare` retains the positive name, pass bit and size. `root_eq` gives the integer readout. `ask_eq` uses the mass bound to justify $d+1$ bits for $d$ questions. |
| [AnnotationQueries](../MathProofs/HasseJump/AnnotationQueries.lean), [AnnotationProgramCost](../MathProofs/HasseJump/AnnotationProgramCost.lean), [AnnotationOptimum](../MathProofs/HasseJump/AnnotationOptimum.lean) | `columns_spec` gives the requested counts including repetitions. `pts_columns` builds one memory before mapping readouts. `report_spec` returns the full histogram and jump number. `answers_spec` identifies the fibres, `inverse` covers both directions on their domains and `pts_index` charges the walk. |
| [AnnotationGrowth](../MathProofs/HasseJump/AnnotationGrowth.lean), [AnnotationOperationBounds](../MathProofs/HasseJump/AnnotationOperationBounds.lean), [AnnotationProgramBounds](../MathProofs/HasseJump/AnnotationProgramBounds.lean) | `Limits` bounds the masks, products in a line and total instructions added. `compile_limits` charges at most six operations per node, including both panels at a fork. The largest temporary key has two child rows and two panels. |
| [AnnotationPacketSize](../MathProofs/HasseJump/AnnotationPacketSize.lean), [AnnotationPreparedTime](../MathProofs/HasseJump/AnnotationPreparedTime.lean) | `packet_size` includes all masks, numerical addresses and root records. `columns_time`, `report_time` and `index_time` give a polynomial in `budget` plus auxiliary input size with a uniform exponent. For varying vertex and label types, `After.compose` charges one run of a supplied generator plus the reader and consumer. |

The layout chooses an ordering of a finite set noncomputably. Bounding the time to produce a suitable numerical packet from the expression remains open. The [full audit](../HasseJumpAudit.lean) adds statement and axiom queries for all 101 public names in the 16 new library files. See the [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-62-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-62-checks).

## Tranche 63 drafts

**G1 · PARTIAL and UNVERIFIED.** The new definitions live in `HasseJump.Frontier.Exact`. On a coded order with $n$ vertices the search receives no decomposition. A width witness enters only the completeness proof. Each table round reads the previous round and keeps the first passing tape at each of $3^n$ keys. The empty list marks a failed entry, whereas a decomposition of the empty graph still has a leaf.

| Modules | Proposed result |
|---|---|
| [BagRegion](../MathProofs/HasseJump/BagRegion.lean), [BagRegionCost](../MathProofs/HasseJump/BagRegionCost.lean) | `regionBit_iff` checks a tree on a region of the original Hasse graph. `pts_regionBit` charges the membership, connectivity and induced-edge scans. |
| [BagCell](../MathProofs/HasseJump/BagCell.lean), [BagTable](../MathProofs/HasseJump/BagTable.lean) | For disjoint interior $S$ and root $B$, `cellBit_iff` requires a tree on their union with exact root, width at most $k$ and $2\lvert S\rvert+1$ records. `retain` needs just one successful candidate, either a leaf or a pair of previous entries under a new root. |
| [BagTableProof](../MathProofs/HasseJump/BagTableProof.lean) | `zone_present` follows the forest split and uses `BagTree.CoversRegion.fork` to combine arbitrary stored witnesses once the child zones are present. After $n+1$ rounds `probe_iff` decides whether the true width is at most $k$. |
| [BagTableSize](../MathProofs/HasseJump/BagTableSize.lean), [BagTableCost](../MathProofs/HasseJump/BagTableCost.lean) | `cell_size` and `bank_size` bound every retained tape and every intermediate table. `pts_nextBank` includes candidate formation, all tests and first-success selection. |
| [BagMinimum](../MathProofs/HasseJump/BagMinimum.lean), [BagMinimumCost](../MathProofs/HasseJump/BagMinimumCost.lean) | Count failed allowances below $n$ and rerun at this count. `minimum_spec` gives exact measured width and $2n+1$ records, `minimum_time` charges the construction of $3^n$ and the whole search. `optimal_spec` combines the two minima in a passing message. |
| [BagCutoff](../MathProofs/HasseJump/BagCutoff.lean), [BagCutoffCost](../MathProofs/HasseJump/BagCutoffCost.lean) | `enough_iff` tests $3^n\le Q(5(t_*+1)+2)$ using $n$ divisions by three. On rejection `boundedOrder` supplies the empty order to the unused exact computation. `improve_time` pays for both branches. |
| [BagAdaptiveTime](../MathProofs/HasseJump/BagAdaptiveTime.lean) | `optimal_time` bounds the unconditional joint search by a polynomial in $Q(5(w+1)+2)+3^n+n$. `adaptive_bound` and `fpt_adaptive` retain the original dependence on actual treewidth $w$. |

Here $Q(i)=(i+4)^{2i+4}$ and $t_*$ is the first successful guess. By `adaptive_spec` the list and guess stay fixed and the reported width never increases. The sufficient condition in `adaptive_exact` is $3^n\le (w+2)^{2(w+1)}$. Exact width within the proposed bound $C((w+2)^{73(w+1)}(n+1))^E$ for all orders remains open.

The [focused audit](../HasseJumpSolutionAudit.lean) and [full audit](../HasseJumpAudit.lean) include `TernaryWidthAudit` and expect 183 and 566 project imports respectively. Both query the axioms of 79 declarations in these modules and three newly public tree lemmas. See the [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-63-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-63-checks).

## Tranche 64 drafts

**G4 · PARTIAL and UNVERIFIED.** The definitions live in `HasseJump.Clique.Search` and its numerical subnamespace `Coded`. For $n$ vertices and $k$ colours the search uses $M(n,k)=(k+1)^n2^{k^2}$ keys and $H=n^2+3n+1$ rounds. Both the directed covers and their symmetric closure come from the coded order. The empty constructor needs one colour.

| Modules | Proposed result |
|---|---|
| [ExpressionKey](../MathProofs/HasseJump/ExpressionKey.lean), [ExpressionSwap](../MathProofs/HasseJump/ExpressionSwap.lean), [ExpressionCap](../MathProofs/HasseJump/ExpressionCap.lean) | `keys_length` counts the partial colourings and future matrices. `swap_paint` absorbs a paint into a vacant name. `cap` supplies a presentation with $n+1$ colours under the loop and symmetry hypotheses. |
| [ExpressionReplace](../MathProofs/HasseJump/ExpressionReplace.lean), [ExpressionCharge](../MathProofs/HasseJump/ExpressionCharge.lean), [ExpressionLength](../MathProofs/HasseJump/ExpressionLength.lean) | `Copy` preserves support, final colours and on-support arcs. A shortest nonempty copy satisfies $s+c+1\le3\lvert X\rvert+e$ for node count $s$, occupied colours $c$ and internal arcs $e$. `compress` yields the uniform bound $H$. |
| [ExpressionFuture](../MathProofs/HasseJump/ExpressionFuture.lean), [ExpressionPool](../MathProofs/HasseJump/ExpressionPool.lean), [ExpressionTable](../MathProofs/HasseJump/ExpressionTable.lean) | `Fits` permits differences on arcs that later joins supply. `Fits.replace` uses one future matrix on both children. `retain` keeps a shortest passing candidate, including when several rows use the same term. |
| [ExpressionComplete](../MathProofs/HasseJump/ExpressionComplete.lean), [ExpressionSearch](../MathProofs/HasseJump/ExpressionSearch.lean), [ExpressionMinimum](../MathProofs/HasseJump/ExpressionMinimum.lean) | `at_round` bounds the length of a replacement after each round. `search_none` and `search_spec` characterize failure and shortest success. `minimum_spec` minimizes palette size before instruction count. |
| [ExpressionTrials](../MathProofs/HasseJump/ExpressionTrials.lean), [ExpressionSpace](../MathProofs/HasseJump/ExpressionSpace.lean), [ExpressionTime](../MathProofs/HasseJump/ExpressionTime.lean) | `minimum_tests` counts test calls in the short-circuit search and its final pass. `bank_size` and `prepared_size` bound encoded data. `report_time`, `first_time` and `indexing_time` start with prepared input. |
| [ExpressionHasse](../MathProofs/HasseJump/ExpressionHasse.lean), [ExpressionQueries](../MathProofs/HasseJump/ExpressionQueries.lean) | `width_comparison` gives $k_U\le k_D\le4k_U$. `prepare_spec` feeds the shortest minimum-palette undirected term to the orientation algorithm. `rank_seek` and `seek_rank` are inverse laws at every size. `vertices_spec` reads back the rank of the actual bumps, and `presentation_independent` compares the returned list with any undirected presentation. |
| [ExpressionRows](../MathProofs/HasseJump/ExpressionRows.lean), [ExpressionRowsCost](../MathProofs/HasseJump/ExpressionRowsCost.lean) | `Coded.rows_eq` matches both association lists to the typed keys in order. `Coded.pts_rows` bounds every prefix of their enumeration using the supplied capacity. |
| [ExpressionClean](../MathProofs/HasseJump/ExpressionClean.lean), [ExpressionRead](../MathProofs/HasseJump/ExpressionRead.lean), [ExpressionJudge](../MathProofs/HasseJump/ExpressionJudge.lean), [ExpressionJudgeCost](../MathProofs/HasseJump/ExpressionJudgeCost.lean) | For generated tapes, `clean_iff` checks disjoint leaves and distinct link operands. `read_spec` adapts the directed arc scan to both interpretations. `judge_eq` checks partial colourings, `finish_eq` checks the full graph, and `pts_judge` and `pts_finish` charge both tests. |
| [ExpressionPoolCode](../MathProofs/HasseJump/ExpressionPoolCode.lean), [ExpressionPick](../MathProofs/HasseJump/ExpressionPick.lean), [ExpressionIteration](../MathProofs/HasseJump/ExpressionIteration.lean) | `candidates_size` allows $2H+1$ instructions before screening. `pick_eq` replaces on a tie in a right fold. `iterate_eq` preserves order and repetitions after each round, and `probe_eq` distinguishes failure from an empty graph witness. |
| [ExpressionProbeCost](../MathProofs/HasseJump/ExpressionProbeCost.lean), [ExpressionPower](../MathProofs/HasseJump/ExpressionPower.lean) | `iterate_size` bounds every intermediate table. `pts_probe` uses padding. `unpad` and `probe_time` charge both powers and their product when the input lacks that padding. |
| [ExpressionScanCost](../MathProofs/HasseJump/ExpressionScanCost.lean), [ExpressionSynthesis](../MathProofs/HasseJump/ExpressionSynthesis.lean), [ExpressionSynthesisTime](../MathProofs/HasseJump/ExpressionSynthesisTime.lean) | `seek_cost` pays for a fold with $n+1$ ticks that can repeat the winning test. `winner_spec` covers the endpoint. `synthesis_time` includes the last probe that writes the tape. `directed_time` and `cover_time` each use their own least palette. |
| [ExpressionFromOrder](../MathProofs/HasseJump/ExpressionFromOrder.lean) | `allowance_poly` absorbs the orientation and private-leaf costs into the search budget. `automatic_report`, `automatic_first` and `automatic_indexing` charge the search, preparation and all five query operations from the order. |

The proposed time and encoded output bounds are polynomial in $M(n,k_U)+n$ for the histogram, jump number and first optimal list. For prefix counts, ranking or unranking and indexed list recovery, add the request size. Indices distinguish feasible sets of required arcs. At maximum size each set is the full bump set of its representative.

The factor $(k_U+1)^n$ prevents this estimate from giving a fixed-parameter bound in $k_U$. The [written route via rank-width](../../research/reports/2026-11-29-hasse-jump-treewidth/DIRECTED-CLIQUE-WIDTH-JUMP.md) allows a wider expression and still needs formalization. Generating the separate shared annotation program with a machine bound also remains open.

The [full audit](../HasseJumpAudit.lean) now expects 598 project imports. `ExpressionSearchAudit` contains statement and axiom queries for 212 declarations, eleven examples and two execution blocks. See the [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-64-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-64-checks).

## Tranche 65 drafts

**PARTIAL and UNVERIFIED.** All new modules await the [bakkie checks](../../VERIFY-196.md#tranche-65-checks). The [paper](../../preprints/hasse-jump-treewidth/paper.tex) and [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-65-replays) cover both bounds.

### G1. Fixed powers of the allowance

In `HasseJump.Frontier.Exact.Power`, the degree $d$ is fixed before receiving an order. The decision uses $Q(5(t+1)+2)^d$ at the first successful guess $t$. The cost constants can depend on $d$.

| Source | Result |
|---|---|
| [BagPowers](../MathProofs/HasseJump/BagPowers.lean) | `gate_iff` tests the power by truncated division. `target_bound` charges even the unused branch. `solve_one` recovers the old adaptive solver. `solve_spec` preserves the jump output and never increases width. `exact_of_width` uses the least possible guess consistent with $w\le5(t+1)$. `small` covers all orders through 39 vertices. |
| [BagPowerRange](../MathProofs/HasseJump/BagPowerRange.lean) | `uniform_iff` characterizes families on which some fixed degree always activates exact search. The sufficient region is $3^n\le(w+2)^{d(w+1)}$. Activation implies the same inequality with $73d$ in place of $d$. `monotone` keeps the entire result after increasing an already sufficient degree. |
| [BagCutoffCost](../MathProofs/HasseJump/BagCutoffCost.lean), [BagPowerCost](../MathProofs/HasseJump/BagPowerCost.lean) | `pts_budget_power` raises the padded allowance to a fixed power. `pts_output` uses its output size to pay for the ternary table. `solve_time` includes the guess, both outputs and the fallback. `exact_family` combines the time and width conclusions. |

A valid fallback may already attain the minimum. The equivalence concerns activation alone. [HasseJumpSolutionAudit](../HasseJumpSolutionAudit.lean) and the full audit each include 25 new pairs of statement and axiom queries, three examples and the degree and rounding checks. The focused import guard is 186.

### G2. Joint audit

[JumpStarAudit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) rejects imported `JumpStar` modules outside the list of 20. It checks the decision and counting consequences under the diameter-five promise. Seven synthetic keys exercise the six emitter families, including both carry destinations. The separate joint proof still requires PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`.

### G4. Optimizing weighted selections

In `HasseJump.Clique.Verifier.Weighted`, each key adds $2k$ optional vertex names to the finite report. No register or table row needs a selection matrix.

| Source | Result |
|---|---|
| [WeightedPorts](../MathProofs/HasseJump/WeightedPorts.lean), [WeightedCrossing](../MathProofs/HasseJump/WeightedCrossing.lean) | `load_bank` recovers the exposed sets of a feasible selection. `crossing_eq` and `remaining_eq` identify the pairs and unused slots. `fork_eq` partitions the score into the child squares and both ordered cross rectangles. |
| [WeightedRows](../MathProofs/HasseJump/WeightedRows.lean), [WeightedInvariant](../MathProofs/HasseJump/WeightedInvariant.lean) | `Draw` relates a pre-pruning row to an anonymous script with a name map. `Draw.report` reads its verifier result. `Draw.payload` computes the internal weight and ports of the global feasible selection. `Draw.accepted` and `attainable` give both directions at the root. |
| [WeightedTable](../MathProofs/HasseJump/WeightedTable.lean), [WeightedOptimum](../MathProofs/HasseJump/WeightedOptimum.lean) | `table_sound` supplies a derivation for each retained row. `Draw.dominated` preserves a row with the same key and at least the original score. `value_eq` identifies the greatest passing score with `maxSel` on the covers of the reachability order. |
| [WeightedRecovery](../MathProofs/HasseJump/WeightedRecovery.lean), [WeightedPresentation](../MathProofs/HasseJump/WeightedPresentation.lean) | `vertices_eq` reads a refined optimum and realizes exactly those bumps. `independent` fixes the listing and varies the directed presentation. `oriented` uses the $4k$ conversion. `signed_winner` clips and trims for a required subset. |
| [WeightedBounds](../MathProofs/HasseJump/WeightedBounds.lean) | `table_bound` gives $L=R'(k)(n+1)^{2k}$ rows. `trials_bound` gives $s(4+L+L^2 2^{2k^2})$ candidates on $s$ nodes. `Draw.bound` uses a quadratic bound even on rejected rows. `refined_bound` in WeightedPresentation adds the pair bits. |
| [WeightedBlocks](../MathProofs/HasseJump/WeightedBlocks.lean), [WeightedLower](../MathProofs/HasseJump/WeightedLower.lean) | `Blocks.presents` builds an edgeless term. `Blocks.realize_marks` pairs nothing and preserves every admissible register assignment. `Blocks.lower` gives at least $(m+1)^{2k}$ rows before acceptance when each colour occurs $m$ times. |

[HasseJumpAudit](../HasseJumpAudit.lean) expects 612 project imports. Its `WeightedPortAudit` checks 69 declarations, five examples and one execution block. The bounds exclude machine costs, and the weighted pruning discards multiplicities. Fixed-parameter running time in the palette alone, weighted indexing, efficient generation of the earlier shared annotation program and the rank-width construction remain open.

## Tranche 66 drafts

**G4 · PARTIAL and UNVERIFIED.** In `HasseJump.Clique.Verifier.Weighted.Ties`, a winner is a feasible required subset maximizing the sum of its integer weights. The input expression presents a directed graph whose reachability is a strict order. The vertex and palette lists cover their types. An undirected Hasse expression can first be oriented with the order supplied. See the [paper](../../preprints/hasse-jump-treewidth/paper.tex), [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-66-replay) and [bakkie checks](../../VERIFY-196.md#tranche-66-checks).

### Keeping all ties

Let $g(e)=\max(w(e),0)$ and $d(e)=\max(-w(e),0)$. For each prefix, count only selections that reach the global maximum for $g$ and have zero total debit. A best selection under the prefix alone can have too little gain.

| Source | Draft result |
|---|---|
| [WeightedTight](../MathProofs/HasseJump/WeightedTight.lean), [WeightedDebits](../MathProofs/HasseJump/WeightedDebits.lean) | `Weighted.Draw.at_value` retains a passing maximum. `unary_child` and `fork_children` propagate retention to every child. `Charges.winner` evaluates gain and debit on the same parse and characterizes signed winners. |
| [WeightedLedger](../MathProofs/HasseJump/WeightedLedger.lean), [WeightedSheet](../MathProofs/HasseJump/WeightedSheet.lean) | `book` uses unconditional maximum tables as filters. A single rejection cell absorbs failed comparisons and positive debits. `accounts` compares grouped multiplicities with a sheet of complete words. `Accounts.mass` bounds the total by two to the power of the local word length. |
| [WeightedCompleteness](../MathProofs/HasseJump/WeightedCompleteness.lean), [WeightedSoundness](../MathProofs/HasseJump/WeightedSoundness.lean) | `survives` stores the word of each tight zero-debit derivation. `trace_cell` reconstructs such a derivation for every live word. `rows_bound` allows one more entry than the maximum table, independently of the weight range. |
| [WeightedCount](../MathProofs/HasseJump/WeightedCount.lean), [WeightedProgram](../MathProofs/HasseJump/WeightedProgram.lean) | `count_eq` identifies the multiplicity with the number of distinct signed winners extending the prefix. `compile_works` and `ask_eq` implement all prefixes with one column and one acceptance bit per root cell. The whole-word sheet is only used in the proof. |
| [WeightedIndex](../MathProofs/HasseJump/WeightedIndex.lean), [AnnotationIndex](../MathProofs/HasseJump/AnnotationIndex.lean) | `query`, `total` and `oriented_total` give the prefix and unconditional counts. The now public `Counter.zip_agrees` identifies a bit prefix with its decisions. `inverse` gives the two binary walks in the word order of the chosen term and palette list. |

### From words to matrices and back

The [leaf positions](../MathProofs/HasseJump/AnnotationProjection.lean) skip both panels at each earlier fork. `Verifier.project_eq` obtains the flags in numerical vertex order. [WeightedOutput](../MathProofs/HasseJump/WeightedOutput.lean) uses them to recover the selected matrix and a realizing extension in `output_spec`. Extra bumps are permitted. A signed winner can even force a list whose actual bump weight is negative.

[AnnotationMasks](../MathProofs/HasseJump/AnnotationMasks.lean) goes in the opposite direction. Each question is the disjunction of fixed matrix entries. Testing singleton matrices gives the addresses. `Verifier.scan_eq` reads the whole word. [WeightedMatrix](../MathProofs/HasseJump/WeightedMatrix.lean) proves `number_output` at each valid index and `output_number` for every winning matrix. Equality concerns numerical index values and the represented relation. The order of annotations can vary across presentations.

### Query costs after preparation

For $n$ vertices, $s$ nodes, $k$ colours and a palette listing of length $b$, put $P=2^{k^2}$, $Z=4+R'(k)(n+1)^{2k}+1+P$, $A=Z^2P^2$ and $D=s(2b^2+2)$. [WeightedPacketSize](../MathProofs/HasseJump/WeightedPacketSize.lean) gives at most $12sA$ instructions and the explicit code bound `budget`. The offset list has $2n$ entries below $D$. There are at most $D$ masks with at most $n^2$ addresses apiece below $n^2$.

[WeightedPacketTime](../MathProofs/HasseJump/WeightedPacketTime.lean) provides `prefix_time`, `index_time` and `After.fixed_palette`. The same bound applies to `output_time` and `number_time` with their extra inputs. Each machine is uniform. For each fixed $k$ the time is polynomial in $n+s+b+1$ and the additional request size. Its degree may depend on $k$. Generation of the packet, offsets and masks from coded inputs and fixed-parameter bounds for arbitrary weights remain open.

The [full audit](../HasseJumpAudit.lean) expects 627 project imports. `WeightedIndexAudit` adds 94 pairs of statement and axiom queries, seven examples and two execution blocks.

## Tranche 67 drafts

**PARTIAL and UNVERIFIED.** See the [three audits and coordinator checks](../../VERIFY-196.md#tranche-67-checks) and the [two replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-67-replays).

### Output depth and exact width

[PacketDepth](../MathProofs/HasseJump/PacketDepth.lean) bounds output depth by $|x|+a+c(\tau(x)+1)$ on the tree machine. Here $a$ covers all literals of the program. A list has a path at least as long as its length. This estimate handles sharing of subtrees and arbitrarily large arithmetic leaves.

[BagBankTime](../MathProofs/HasseJump/BagBankTime.lean) defines `Frontier.Exact.Power.finalTable` at the least width, after $n+1$ rounds. It has $3^n$ entries even when many cells fail. For Hasse treewidth $w$ put $U=(w+2)^{w+1}$. The predicate `Affordable` requires a run on all orders with time polynomial in $U+n$ on the specified family. On the tree machine `affordable_iff` characterizes this property for the full table by a single fixed exponent activating the cutoff on the whole family.

* `region_of_affordable` applies to any writer of at least that many cells. [BagPowerGrowth](../MathProofs/HasseJump/BagPowerGrowth.lean) turns $3^n\le C(U+n+1)^e$ into $3^n\le U^d$ for one $d$ depending only on $C,e$.
* `affordable_of_region` uses the least-width and final-bank machines with generated padding in every cost model. The existing gate equivalence supplies the region. Finding exact width or a single optimal tape within the same bound on unrestricted inputs remains open.

### Exact reply lists

[CountingBinary](../MathProofs/HasseJump/CountingBinary.lean) pairs each retained tagged question with a least-significant-first list of natural digits in base two. The empty list denotes zero. `Batch.bits_spec` gives length and digit range. `bits_size` charges the full list of pairs. The weighted sum of the digits uses charged powers and arithmetic, yielding `unpack_time` and `unbox_time` without bounding the decoded leaf by its unary size.

[CountingBinaryCost](../MathProofs/HasseJump/CountingBinaryCost.lean) proves `JumpReduction.readBits_eq` and `binary_cost`. They bound question generation, the sizes of both lists, decoding and the original reader on genuine replies. [JumpStarCounting](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) applies this to every source in `SharpW1` as `Matrix.sharp_binary`. The oracle supplies the digits. Executing the counter still requires a separate time hypothesis.

### Matrix operations on named tapes

| Source | What is charged or proved |
|---|---|
| [AnnotationRoutes](../MathProofs/HasseJump/AnnotationRoutes.lean) and [AnnotationTags](../MathProofs/HasseJump/AnnotationTags.lean) | Leaf rows omit loops. Both directed panels use the child frames at the fork. Tag $v+1$ locates vertex $v$ even with permuted leaves and repeated colours. |
| [AnnotationRouteTape](../MathProofs/HasseJump/AnnotationRouteTape.lean), [AnnotationRouteCost](../MathProofs/HasseJump/AnnotationRouteCost.lean) and [AnnotationRouteTime](../MathProofs/HasseJump/AnnotationRouteTime.lean) | `Routes.generate_eq` identifies the two lists on valid full terms. `pts_generate` charges the scan and lookup in every cost model. Each new block depends only on the stack and current instruction with the fixed environment. |
| [AnnotationMatrix](../MathProofs/HasseJump/AnnotationMatrix.lean) and [AnnotationMatrixSpec](../MathProofs/HasseJump/AnnotationMatrixSpec.lean) | `Routes.rank` and `seek` generate the lists from the tape. `sizes` and `signed` prove both directions of `RoundTrips` on the corresponding prepared packets. The index is numerical and the selection is a relation. |
| [AnnotationMaximum](../MathProofs/HasseJump/AnnotationMaximum.lean) | `optimal_spec` locates the last occupied size, recovers the rank, and gives a minimum-jump list whose actual bumps equal the selected pairs. Signed winners in general imply only containment. |
| [AnnotationUniform](../MathProofs/HasseJump/AnnotationUniform.lean) | `Sparse.Circuit.matrix_times` gives one degree for all palettes after cardinality packet preparation. Apply `Weighted.Ties.After.fixed_palette` to `Routes.signed_times` for a polynomial whose degree can grow with the palette. |

### Cost of the full signed directory

[WeightedLayout](../MathProofs/HasseJump/WeightedLayout.lean) embeds every retained row in the directory at zero debit. [WeightedLineInput](../MathProofs/HasseJump/WeightedLineInput.lean) gives a link-free named tape with $k+1$ colours, $m$ vertices per colour and two empty weight lists. Its code size is at most $6(k+12)^2(m+1)^2$. The directory has at least $(m+1)^{2(k+1)}$ entries before applying the acceptance bits.

[PacketObstruction](../MathProofs/HasseJump/PacketObstruction.lean) turns this growth into a contradiction for any fixed time exponent. [WeightedLineTime](../MathProofs/HasseJump/WeightedLineTime.lean) specializes it in `Weighted.Lines.Full.no_fpt` and `exact_writer`. Even matching the directory length on just these inputs excludes a palette-parameterized FPT writer on the tree machine. A fixed-palette construction time, a smaller signed representation and a uniform algorithm for arbitrary weights are separate open questions.

## Tranche 68 drafts

**PARTIAL and UNVERIFIED.** See the [paper statements](../../preprints/hasse-jump-treewidth/README.md#tranche-68-draft), [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-68-replays) and [verification plan](../../VERIFY-196.md#tranche-68-checks).

### Writing the bank on a family of orders

[BagBankFPT](../MathProofs/HasseJump/BagBankFPT.lean) keeps the writer total on orders and restricts its time guarantee to a family. For the complete ternary table on the tree machine, `Power.fpt_iff_slices`, `fpt_iff_gates` and `fpt_iff_bounded` give three equivalent conditions.

* At each width a possibly different program has polynomial time on the slice.
* One exponent per width activates exact search throughout that slice.
* There is a bound $N(w)$ on the vertex count there.

The last condition suffices in every cost model. Substitute $N(w)$ in the unconditional time bound to get degree zero. The machine never evaluates $N$. Conversely the output depth bound on each slice applies even to arbitrary cells of the same type when the length is at least $3^n$. In `discrete_width` every antichain has width zero, including the empty one. In `no_fpt_writer` matching this length on the antichains alone excludes an FPT writer on all orders. The argument leaves room for smaller outputs.

### Running a counter that returns only digits

[CountingOracleCost](../MathProofs/HasseJump/CountingOracleCost.lean) generalizes the cost of attaching the saved question to an answer of any coded type in `JumpReduction.tagged_time`. [CountingBinaryRun](../MathProofs/HasseJump/CountingBinaryRun.lean) specializes it to `Batch.binaryAnswer`. For $n$ vertices use $n!\le 2^r$ with $2r\le n^2$. The digits and pairing node cost at most $3r+5$, within the code of the tagged question. The list bound `mail_size` includes repeated occurrences and needs no running time assumption.

Given an FPT binary counter on the diameter-four promise, `binary_run` bounds asking, counting every occurrence, decoding and the two list sizes together. The results `binary_transcript` and `fpt_of_binary` give the transcript and source value separately. [JumpStarCounting](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) applies both to every source in the project's bounded clause width counting class in `JumpStar.Matrix.sharp_binary_run`. This joint statement depends on the pinned PR #194.

### Evaluating a named expression without a prepared packet

The namespace is `HasseJump.Clique.Verifier.Sparse.Dense`. There is a separate machine for each $k>0$. It takes the vertex count, a list covering the palette (repetitions allowed) and the named tape. Semantic claims require a valid term covering the vertex set.

| Source | Invariant or operation |
|---|---|
| [AnnotationDense](../MathProofs/HasseJump/AnnotationDense.lean) and [AnnotationDenseGrid](../MathProofs/HasseJump/AnnotationDenseGrid.lean) | `Models` compares every natural-valued test against the ledger modulo $2^d$. Map and product preserve the comparison. `pack_table` regroups duplicates over every report and size $0$ through $n$ after each node. |
| [AnnotationDenseTape](../MathProofs/HasseJump/AnnotationDenseTape.lean) | `scan` preserves any old stack and consumes the exact question width from any starting offset. The product of the child frames precedes the two directed panels. |
| [AnnotationDenseCost](../MathProofs/HasseJump/AnnotationDenseCost.lean) and [AnnotationDenseLookup](../MathProofs/HasseJump/AnnotationDenseLookup.lean) | Fixed finite reports and panels receive numerical codes. `Lookup.apply` builds fixed finite functions by branching. Sizes, offsets, guards, coefficients and products use list and binary operations. |
| [AnnotationDenseStep](../MathProofs/HasseJump/AnnotationDenseStep.lean) and [AnnotationDenseTime](../MathProofs/HasseJump/AnnotationDenseTime.lean) | `pts_tick` charges each instruction. With grid code size $g$ and colour list length $b$, each step adds at most one frame of size `listBudget g (g + 3*d + 2)` and advances at most $2b^2+2$. `pts_stack` bounds all prefixes, even on malformed tapes. |
| [AnnotationDenseQuery](../MathProofs/HasseJump/AnnotationDenseQuery.lean) | For $m$ masks take $d=m+1$. The mass bound gives exact counts. The root is shared across columns. `ask_eq` and `index_eq` compare with the prepared program, including the padding of the answer words. |
| [AnnotationDenseMatrix](../MathProofs/HasseJump/AnnotationDenseMatrix.lean) and [AnnotationDenseSpec](../MathProofs/HasseJump/AnnotationDenseSpec.lean) | `histogram`, `round_trips`, `optimal_spec` and `fixed_palette` cover cardinality queries, matrix indexing and list recovery with the order supplied for decoding. |
| [AnnotationDenseAnswer](../MathProofs/HasseJump/AnnotationDenseAnswer.lean) | `pts_solve` includes construction of the strict path order and checks for cycles and an out-of-range index. `zero_valid` covers the empty order. On success `solve_spec` gives the jump number, exact bumps of a minimum-jump list and the original numerical rank. |

The indices refer to feasible selections in annotation order. The optimum count is the number of distinct maximum-cardinality bump sets. It need not count all minimum-jump lists. The construction bypasses packet emission. Its finite tables can grow with $k$. Uniform FPT time for direct evaluation, polynomial generation of the shared packet at fixed palette, FPT expression finding and general signed-weight FPT algorithms remain open.

## Tranche 69 drafts

**PARTIAL and UNVERIFIED.** The [coordinator checklist](../../VERIFY-196.md#tranche-69-checks) covers all three audit roots. See also the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-69-replays).

### Width search on the nonisolated vertices

In `HasseJump.Frontier.Exact.Active`, let $n$ be the order size, $w$ the Hasse treewidth, $m$ the number of vertices incident to Hasse edges and $U=(w+2)^{w+1}$. The vertex names stay in the original range.

| Source | Invariant or operation |
|---|---|
| [BagActiveRows](../MathProofs/HasseJump/BagActiveRows.lean) and [BagActiveBank](../MathProofs/HasseJump/BagActiveBank.lean) | `in_support` tests both ends of every cover. `separate` cuts ancestor comparisons across the support boundary, making the support downward closed with empty exterior boundary. `present` and `core` give a successful entry after $m+1$ rounds at any feasible width. Each table has $3^m$ cells. |
| [BagActiveAttach](../MathProofs/HasseJump/BagActiveAttach.lean) and [BagActiveMinimum](../MathProofs/HasseJump/BagActiveMinimum.lean) | `expand_pass` restores a singleton tip and an empty fork for each isolate. `searchAt_iff` checks expanded candidates against the whole order. `bestTape_spec` gives minimum width and $2n+1$ records, including the empty case. `joint_spec` also covers the automatic jump result. |
| [BagActiveCost](../MathProofs/HasseJump/BagActiveCost.lean) and [BagActiveTime](../MathProofs/HasseJump/BagActiveTime.lean) | The cost includes finding the support, constructing the table, expanding candidates and selecting the least passing width. `bestTape_time` is polynomial in $3^m+n$. `joint_time` includes the width guess and jump solver. |
| [BagActiveCutoff](../MathProofs/HasseJump/BagActiveCutoff.lean) and [BagActiveCutoffCost](../MathProofs/HasseJump/BagActiveCutoffCost.lean) | For fixed $d$, `test` divides the budget by three $m$ times. `extends_old` retains the old exact branch. `guarded_spec` preserves the jump result and never increases the reported width over the automatic decomposition. `guarded_time` bounds the run by $C_d((w+2)^{73(w+1)}(n+1))^{E_d}$. By `exact_on`, $3^m\le (U(n+1))^d$ suffices for minimum width. |
| [BagActiveWriter](../MathProofs/HasseJump/BagActiveWriter.lean) and [BagActiveFPT](../MathProofs/HasseJump/BagActiveFPT.lean) | On the tree machine, writing the reduced table on a family in time polynomial in $U+n$ is equivalent to enabling the branch throughout the family at some fixed $d$ (`affordable_iff_enabled`). With arbitrary parameter dependence, `writer_iff` requires exactly $3^m\le h(w)(n+1)^e$ for some $h$ and common $e$. This also suffices for `joint` in any model (`joint_of_small`). |
| [BagActiveMatching](../MathProofs/HasseJump/BagActiveMatching.lean) | Antichains take one cell even at $d=0$ (`discrete_exact` in the writer file). Lifting an antichain of size $r$ retains all $2r$ vertices at width at most one. `no_matching_writer` excludes FPT output of even arbitrary cells of this length on these inputs. |

The obstruction concerns explicit table emission. Computing only the width or one minimum-width tape on every order in the automatic solver’s time bound remains open.

### Canonical digits for the target and source

| Source | Invariant or operation |
|---|---|
| [CountingEncode](../MathProofs/HasseJump/CountingEncode.lean) and [CountingEncodeTime](../MathProofs/HasseJump/CountingEncodeTime.lean) | `CountingEncode.write` shares the count $a$ across $L$ cells, tests $2^i\le a$ and keeps the corresponding bits in increasing position order. Zero gives the empty list. `panel_size` bounds the intermediate code by $6L+1$. `write_time` is polynomial in the bit length of $a$ plus $L$. `write_eq` assumes sufficient width. |
| [CountingEncodeBound](../MathProofs/HasseJump/CountingEncodeBound.lean) | `HasWidth` requires an FPT program producing a sufficient width and a separate FPT bound on its numerical value. `word_iff` charges encoding and decoding under that condition. |
| [CountingEncodeEnds](../MathProofs/HasseJump/CountingEncodeEnds.lean) | `AnchorOrder.Batch.counter_iff` uses $n^2+1$ from the diameter-four instance with deletion length as parameter. `WeightedCNF.source_width` reads $v+1$ from the formula on $v$ variables produced by the parsimonious reduction. `source_iff` applies to every member of the bounded clause width counting class. |
| [CountingEncodeRun](../MathProofs/HasseJump/CountingEncodeRun.lean) and [JumpStarEncode](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarEncode.lean) | `JumpReduction.word_cost` charges the caller, questions, tagged binary replies, recovery and source digits on genuine mail. Given an FPT counter, `word_run` returns the mail and digits together. The joint `JumpStar.Matrix.sharp_word` accepts either counter convention. |

The conditional execution claim leaves the existence of such a counter open. The joint file requires the pinned PR #194 sources.

### A numerical interpreter for all palettes

The namespace is `HasseJump.Clique.Verifier.Sparse.Dense.Reader`. A directory contains only palette data. The vertex count, colour list, tape and query remain instance data.

| Source | Invariant or operation |
|---|---|
| [AnnotationCopies](../MathProofs/HasseJump/AnnotationCopies.lean) and [AnnotationBook](../MathProofs/HasseJump/AnnotationBook.lean) | `Copies` compares sums against every test after reindexing. `Moves` transports binary ledgers through products, collection and regrouping. `Good` requires injective labels and exact finite tables, allowing different enumerations of reports and panels. |
| [AnnotationDomain](../MathProofs/HasseJump/AnnotationDomain.lean) and [AnnotationGenerate](../MathProofs/HasseJump/AnnotationGenerate.lean) | `Domain.covered` underlies enumeration of the four layers of marked records and all Boolean panels. Deduplication and first positions give addresses. `generate_good` supplies correct directories from the explicit list construction. |
| [AnnotationInterpreter](../MathProofs/HasseJump/AnnotationInterpreter.lean), [AnnotationSimulate](../MathProofs/HasseJump/AnnotationSimulate.lean) and [AnnotationAgreement](../MathProofs/HasseJump/AnnotationAgreement.lean) | `Describes.fold` relates intermediate stacks and offsets, including underflow. `ask_eq` compares padded binary words with the fixed-palette scan on typed tapes. It allows repeated colours. |
| [AnnotationBookCost](../MathProofs/HasseJump/AnnotationBookCost.lean), [AnnotationPushCost](../MathProofs/HasseJump/AnnotationPushCost.lean) and [AnnotationReaderBase](../MathProofs/HasseJump/AnnotationReaderBase.lean) | Total lookups have defaults. `pts_push`, `pile_size` and `pts_ask` charge numerical operations and control growth through every prefix, even on arbitrary data. |
| [AnnotationReaderQuery](../MathProofs/HasseJump/AnnotationReaderQuery.lean) and [AnnotationReaderSpec](../MathProofs/HasseJump/AnnotationReaderSpec.lean) | `pts_solve` includes strict path recovery. `histogram` and `round_trips` handle prefix counts and selection indexing. `solve_spec` returns the jump number, exact bump matrix and an optimal list at the requested optimum index. `cycle` and `reject` cover cyclic presentations and out-of-range indices. |
| [AnnotationReaderTime](../MathProofs/HasseJump/AnnotationReaderTime.lean) | `palette_advice` supplies one directory family for all four operations. `solver_slices` has one polynomial degree across all positive palettes with a separate program for each. `queries_fpt` charges one generator call with any time bound depending only on $k$. `solver_fpt` also requires correct directories. |

The semantic guarantees assume a valid, full named expression on a positive palette. For an acyclic presentation the list of colours must cover the palette. Optimum indices enumerate distinct maximum-cardinality feasible selections in expression order. Several optimal extensions may share one selection.

A Lean definition of `generate` supplies no `M.Runs` witness by itself. Tranche 70 supplies the draft machine proof for this generator. Polynomial preparation of the shared packet at fixed palette, FPT expression finding and arbitrary signed-weight FPT algorithms remain open.

## Tranche 70 drafts

**PARTIAL and UNVERIFIED.** The [paper notes](../../preprints/hasse-jump-treewidth/README.md#tranche-70-draft) and [finite controls](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-70-replays) accompany these sources. See the [three audit scopes](../../VERIFY-196.md#tranche-70-checks) for bakkie.

### Component search and the automatic report

The namespace is `HasseJump.Frontier.Exact.Blocks`. Keep original vertex names. Write $b$ for the largest component size, zero when the order is empty.

| Sources | Argument |
|---|---|
| [BagBlocksRows](../MathProofs/HasseJump/BagBlocksRows.lean) and [BagBlocksKeys](../MathProofs/HasseJump/BagBlocksKeys.lean) | The maximum reachable name labels a component. Loops handle isolates. `closed_eq` identifies a nonempty neighbour-closed subset of one component with the whole component. `keys` includes every local ternary assignment and one empty-boundary key per suffix of labels, including the empty suffix. |
| [BagBlocksLocal](../MathProofs/HasseJump/BagBlocksLocal.lean), [BagBlocksSplit](../MathProofs/HasseJump/BagBlocksSplit.lean) and [BagBlocksSuffix](../MathProofs/HasseJump/BagBlocksSuffix.lean) | Restrict a witnessing forest to a component. The right region of its first split is closed and too small to fill the component. It must be empty. `entrance` takes the left child with one fewer interior vertex. `suffix_present` joins it to the remaining suffix with one empty fork. |
| [BagBlocksMinimum](../MathProofs/HasseJump/BagBlocksMinimum.lean), [BagBlocksCost](../MathProofs/HasseJump/BagBlocksCost.lean) and [BagBlocksTime](../MathProofs/HasseJump/BagBlocksTime.lean) | `bestTape_spec` gives the minimum width and $2n+1$ records. `bestTape_time` charges polynomial time in $3^b+n$ from the order. `joint_time` adds the earlier jump allowance to the polynomial argument. |
| [BagBlocksFPT](../MathProofs/HasseJump/BagBlocksFPT.lean) and [BagBlocksMatching](../MathProofs/HasseJump/BagBlocksMatching.lean) | `writer_iff` characterizes FPT writing of this table on the tree machine by $3^b\le h(w)(n+1)^e$. The condition also suffices for the joint report in any model. `matching_bound` gives at most $20r+1$ cells on $r$ private pairs. Connected inputs can still force $3^n$ cells. |
| [BagBlocksGuard](../MathProofs/HasseJump/BagBlocksGuard.lean) and [BagBlocksGuardCost](../MathProofs/HasseJump/BagBlocksGuardCost.lean) | `check_iff` compares $3^b$ to nine times the earlier budget by repeated division. A rejected branch gets an empty order. `guarded_spec` bounds the returned width by the earlier answer, `preserves_exact` retains all exact cases and `matching_exact` covers every matching. `guarded_time` charges both branches at fixed degree. |

### Nonadaptive reduction to individual positions

| Sources | Argument |
|---|---|
| [CountingPosition](../MathProofs/HasseJump/CountingPosition.lean) and [CountingScan](../MathProofs/HasseJump/CountingScan.lean) | `CountingPosition.lookup_time` caps the index at the list length. `counter_iff` uses a computable and numerically FPT-bounded width to recover the exact count by a single map over its positions. The instance stays in the environment. The decision size adds only the bit length of the position. `four_iff` and `source_iff` discharge the width obligation. |
| [CountingBitRows](../MathProofs/HasseJump/CountingBitRows.lean) | `expand` asks $n^2+1$ positions, each with its own copy of the target. The original code size $Q$ bounds the number of calls. `questions_le` gives $Q(2Q+5)$ for the expanded list and `replies_le` gives $4Q$ for tagged padded replies. |
| [CountingBitCost](../MathProofs/HasseJump/CountingBitCost.lean) and [CountingBitRun](../MathProofs/HasseJump/CountingBitRun.lean) | In `WeightedCNF.JumpReduction`, `position_cost` charges the caller on genuine replies. `position_replies` charges the nested maps of a supplied FPT position solver. `position_run` returns the transcript and the source digits together. |
| [JumpStarPosition](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarPosition.lean) | `JumpStar.Matrix.sharp_position` uses the pinned PR #194 imports. The batch is fixed in advance. Its number of calls can depend on instance size. No efficient counter or digit solver is constructed. |

### Generating the palette directory

The new namespace is `HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire`. The runtime uses only lists, pairs, Booleans and natural leaves. For positive $k$, decoding takes all natural colours modulo $k$.

| Sources | Argument |
|---|---|
| [AnnotationData](../MathProofs/HasseJump/AnnotationData.lean), [AnnotationExpand](../MathProofs/HasseJump/AnnotationExpand.lean) and [AnnotationExpandSpec](../MathProofs/HasseJump/AnnotationExpandSpec.lean) | `Can.expand` charges a fold over reversed input with a doubling accumulator. The set interpretation turns a cons into insertion. `entries_eq` and `masks_eq` identify the decoded enumerations with the original lists before deduplication. |
| [AnnotationCompare](../MathProofs/HasseJump/AnnotationCompare.lean), [AnnotationCompareTime](../MathProofs/HasseJump/AnnotationCompareTime.lean) and [AnnotationAddress](../MathProofs/HasseJump/AnnotationAddress.lean) | Compare decoded sets by mutual inclusion. `can_pool` charges keeping last occurrences. `locate_eq` reads the first one in a comparison vector, including the default length on a miss. |
| [AnnotationTestLists](../MathProofs/HasseJump/AnnotationTestLists.lean), [AnnotationTestRoot](../MathProofs/HasseJump/AnnotationTestRoot.lean) and [AnnotationTestCost](../MathProofs/HasseJump/AnnotationTestCost.lean) | Universal and existential scans of witnesses survive repeated records. `finalTest_eq` and `pts_finalTest` cover the root test on four marking levels. |
| [AnnotationGuard](../MathProofs/HasseJump/AnnotationGuard.lean) and [AnnotationGuardCost](../MathProofs/HasseJump/AnnotationGuardCost.lean) | A pair of distinct vertices can witness a slot collision. Scan the requested entries to test support. `hasPair_eq` handles duplicates and identified names. |
| [AnnotationMix](../MathProofs/HasseJump/AnnotationMix.lean), [AnnotationMixStart](../MathProofs/HasseJump/AnnotationMixStart.lean), [AnnotationRewire](../MathProofs/HasseJump/AnnotationRewire.lean) and [AnnotationRewireTime](../MathProofs/HasseJump/AnnotationRewireTime.lean) | `mergeData_eq` takes products at each level and `startData_eq` keeps both marking choices. `Matches.store` and `RuleTime.store` lift the same relabelling and old-label arc rule through all levels. |
| [AnnotationUnaryData](../MathProofs/HasseJump/AnnotationUnaryData.lean), [AnnotationSplice](../MathProofs/HasseJump/AnnotationSplice.lean) and [AnnotationSpliceCost](../MathProofs/HasseJump/AnnotationSpliceCost.lean) | `paint_eq` and `link_eq` implement the unary rules. `forkData_eq` preserves both directions of the panel request. The occupied list at the outer level determines all spent slots. |
| [AnnotationFill](../MathProofs/HasseJump/AnnotationFill.lean) and [AnnotationFillTime](../MathProofs/HasseJump/AnnotationFillTime.lean) | `fill_eq` identifies the whole directory including address order. `pts_fill` charges tabulation in the code size of the generated lists and palette. |
| [AnnotationUniformReader](../MathProofs/HasseJump/AnnotationUniformReader.lean) | `generate_runs` uses the list machine on positive palettes and a single constant at zero. `uniform_queries` and `uniform_solver` now include generation once per complete query. Their semantic guarantees come from [AnnotationReaderSpec](../MathProofs/HasseJump/AnnotationReaderSpec.lean) with `generate_good`. |

The dependence on the palette includes repeated power sets. The solver still expects a supplied named expression, the vertex count and a covering colour list. It indexes maximum-cardinality feasible selections. No claim here charges generation of the reusable expression packet or gives a uniform signed-weight algorithm.

## Tranche 71 drafts

**PARTIAL and UNVERIFIED.** The [paper](../../preprints/hasse-jump-treewidth/paper.tex) covers tranche 71 and the PDF still covers tranche 42. See the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-71-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-71-checks). The last completed library audit covers tranche 21.

### Searching by two boundaries

All names are under `HasseJump.Frontier.Exact.Slices`. Here $L$ is the search cutoff, $k\le L$ a trial width and $w$ the true Hasse treewidth.

| Sources | Argument |
|---|---|
| [BagSlicesRows](../MathProofs/HasseJump/BagSlicesRows.lean) and [BagSlicesKeys](../MathProofs/HasseJump/BagSlicesKeys.lean) | Compute the greatest reachable name after deleting a boundary. A key records the interior selected by an earlier component and a suffix of current labels, paired with the current boundary. Both boundary words have length at most $L+1$. |
| [BagSlicesSplit](../MathProofs/HasseJump/BagSlicesSplit.lean) and [BagSlicesTable](../MathProofs/HasseJump/BagSlicesTable.lean) | `first_part` removes the first whole component. `entrance` finds its forest maximum and the next interface. `present` supplies both children after strictly fewer rounds and uses the existing checked update. |
| [BagSlicesMinimum](../MathProofs/HasseJump/BagSlicesMinimum.lean) | `least_eq` counts exactly $\min(w,L+1)$ failed probes. `bestTape_spec` and `joint_spec` assume $w\le L$. |
| [BagSlicesCost](../MathProofs/HasseJump/BagSlicesCost.lean) and [BagSlicesRun](../MathProofs/HasseJump/BagSlicesRun.lean) | Word generation, key products, synchronous rounds, all probes and final selection cost a polynomial in $(n+1)^{L+1}$ plus the input code size. |
| [BagSlicesTime](../MathProofs/HasseJump/BagSlicesTime.lean) | `automaticJoint_spec` uses five times the successor of the computed guess as cutoff. `automaticJoint_time` gives XP time with no width input. |
| [BagSlicesGuard](../MathProofs/HasseJump/BagSlicesGuard.lean) and [BagSlicesAdaptive](../MathProofs/HasseJump/BagSlicesAdaptive.lean) | `adaptive_time` keeps the automatic time bound for fixed $K,d$. `adaptive_exact` covers $w\le K$ or $n+1\le(w+6)^d$. Above the cutoff the previous component solver supplies the tape. |
| [BagSlicesBank](../MathProofs/HasseJump/BagSlicesBank.lean), [BagSlicesRange](../MathProofs/HasseJump/BagSlicesRange.lean) and [BagSlicesWriter](../MathProofs/HasseJump/BagSlicesWriter.lean) | `writer_iff` characterizes whole-table emission on the tree machine within the specified width dependence. `exact_of_writer` gives one pair of cutoff constants covering that family. The lower bound counts all repetitions. It does not apply to output of a single tape. |

### Total recovery from answer rows

| Sources | Argument |
|---|---|
| [CountingMail](../MathProofs/HasseJump/CountingMail.lean) and [CountingMailWord](../MathProofs/HasseJump/CountingMailWord.lean) | `Batch.finish_digits` takes the modulus inside the map. `JumpReduction.TotalMail` and `TotalWord` bound time, quotient bit length and written output on arbitrary tagged mail with its actual size charged. |
| [CountingTape](../MathProofs/HasseJump/CountingTape.lean) and [CountingTapeCost](../MathProofs/HasseJump/CountingTapeCost.lean) | `CountingPosition.fill_tape` reconstructs the original tagged replies on genuine rows. Two accesses per address suffice. `fill_time` charges only the caller's generated question code. |
| [CountingTapeRun](../MathProofs/HasseJump/CountingTapeRun.lean) and [CountingTapeSolve](../MathProofs/HasseJump/CountingTapeSolve.lean) | `JumpReduction.tape_cost` charges regeneration, sampling, reconstruction and output for every Boolean tape. `tape_run` includes the solver under the individual digit hypothesis and retains the Boolean tape. |
| [JumpStarMail](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarMail.lean) and [JumpStarTape](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTape.lean) | Joint with the pinned PR #194. `JumpStar.Matrix.sharp_tape` gives the same reduction for all these guarantees. The nonadaptive call count may depend on input size. |

### Compiling all prefix queries once

The namespace is `HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates`. This is a dense grid program for cardinalities. No result identifies its instruction sequence with the earlier sparse compiler's output.

| Sources | Argument |
|---|---|
| [AnnotationGates](../MathProofs/HasseJump/AnnotationGates.lean) and [AnnotationGateSpec](../MathProofs/HasseJump/AnnotationGateSpec.lean) | `emit` resolves every transition and panel word. `Realizes.read` reconstructs arbitrary packed frames including duplicates. `scan` gives equality of stacks even on missing frames. |
| [AnnotationGateEmit](../MathProofs/HasseJump/AnnotationGateEmit.lean) and [AnnotationGateRun](../MathProofs/HasseJump/AnnotationGateRun.lean) | Charge line generation with the book as data and arbitrary gate execution without it. The grid, precision and panel area bound the growth of the stack. |
| [AnnotationGatePacket](../MathProofs/HasseJump/AnnotationGatePacket.lean) and [AnnotationGateCost](../MathProofs/HasseJump/AnnotationGateCost.lean) | `root_eq` through `solve_eq` relate the packet to the numerical reader. `pts_columns` evaluates one root before mapping over sizes. Both address lists, the path matrix and acyclicity bit are part of the packet. |
| [AnnotationGateBatch](../MathProofs/HasseJump/AnnotationGateBatch.lean) | `build_time` charges generation and packet size. `all_batches` gives one compilation per query list. `histogram`, `indices` and `answers_eq` transfer the earlier interpretation to positive palettes, with validity and coverage required for the semantic claims. |

Efficient generation of the earlier sparse and signed packet formats, fixed-parameter discovery of a minimum palette and arbitrary signed weights remain open.

## Tranche 72 drafts

**PARTIAL and UNVERIFIED.** See [the three audits](../../VERIFY-196.md#tranche-72-checks), [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-72-replays) and [paper labels](../../preprints/hasse-jump-treewidth/README.md#tranche-72-draft). All machine bounds below await a fresh build.

### Boundary words in one component

In `HasseJump.Frontier.Exact.District`, let $m$ be the largest Hasse component size, $w$ the treewidth and $n$ the order size. Both words come from one original component. The active interior may still extend over more than one component.

| Sources | Argument |
|---|---|
| [BagDistrictKeys](../MathProofs/HasseJump/BagDistrictKeys.lean), [BagDistrictSplit](../MathProofs/HasseJump/BagDistrictSplit.lean) and [BagDistrictTable](../MathProofs/HasseJump/BagDistrictTable.lean) | `Located` relates a region to a key. The split reuses [`Slices.parts`](../MathProofs/HasseJump/BagSlicesTable.lean). When the old boundary is empty the left child can start in a different component. The right child advances its threshold. `present` gives the table invariant. |
| [BagDistrictMinimum](../MathProofs/HasseJump/BagDistrictMinimum.lean), [BagDistrictCost](../MathProofs/HasseJump/BagDistrictCost.lean) and [BagDistrictRun](../MathProofs/HasseJump/BagDistrictRun.lean) | `least_eq` and `bestTape_spec` give the cutoff result. `cutoff_time` accounts for enumeration, both local indices and the rounds of the table. |
| [BagDistrictTime](../MathProofs/HasseJump/BagDistrictTime.lean) | `automaticJoint_spec` gives the jump result and a minimum-width decomposition with $2n+1$ records. In `automaticJoint_time` the component term is $(m+1)^{5(w+1)+1}$. |
| [BagDistrictGuard](../MathProofs/HasseJump/BagDistrictGuard.lean), [BagDistrictGuardCost](../MathProofs/HasseJump/BagDistrictGuardCost.lean) and [BagDistrictRange](../MathProofs/HasseJump/BagDistrictRange.lean) | `shrink_eq` implements a power test by division. `guarded_time` keeps the automatic time bound. For fixed $K,d$, `guarded_exact` gives exact width if $w\le K$ or $m+1\le(w+6)^d$. `preserves_exact` covers all earlier successes via the adaptive fallback. |
| [BagDistrictBank](../MathProofs/HasseJump/BagDistrictBank.lean), [BagDistrictWriter](../MathProofs/HasseJump/BagDistrictWriter.lean) and [BagDistrictFPT](../MathProofs/HasseJump/BagDistrictFPT.lean) | Put $D=(m+1)^{w+1}$. On a family, `uniform_iff` and `writer_iff` relate activation at one fixed degree and writing the full table on the tree machine to polynomial growth of $D$ in $(w+2)^{w+1}+n$. With arbitrary width factors `fpt_iff` requires $D\le f(w)(n+1)^e$. `joint_of_demand` gives sufficiency for the joint report in every model. `slices_poly` allows a separate degree at each width. |

The lower bounds charge the complete list with repetitions. The automatic time bound for a single minimum-width tape on all orders remains open.

### One list of binary decisions

| Sources | Argument |
|---|---|
| [CountingLayout](../MathProofs/HasseJump/CountingLayout.lean) and [CountingLayoutCost](../MathProofs/HasseJump/CountingLayoutCost.lean) | `CountingPosition.Flat.layout_flatten` and `restore_flatten` recover the row boundaries by prefix sums. `restore_time` charges reads by the generated indices. Absent bits give false and trailing bits are unused. |
| [CountingWordTable](../MathProofs/HasseJump/CountingWordTable.lean) and [CountingFlat](../MathProofs/HasseJump/CountingFlat.lean) | `WeightedCNF.WordTable` charges written question code separately from target size and parameter. `JumpReduction.flat_table` supplies this interface with at most $Q$ questions of total code size at most $Q(2Q+5)$ for original question code size $Q$. Caller time and written result size are bounded on every reply list. Genuine replies give the count. |
| [CountingSubstitute](../MathProofs/HasseJump/CountingSubstitute.lean) and [CountingReplace](../MathProofs/HasseJump/CountingReplace.lean) | `WordTable.evaluate_correct` and `evaluate_time` restore the rows for a second truth table. `row_overhead` counts two units per row including empty rows. `substitute_iff` requires an FPT bound on the written concatenation on actual source inputs. `substitute_of_size` supplies it from a bound in the new target's measure. |
| [JumpStarFlat](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarFlat.lean) | Joint with the pinned PR #194, `JumpStar.Matrix.sharp_flat` gives the same list for every guarantee. The execution in `WordTable.run` retains the answers and the source word and assumes an FPT target decider. |

### Signed queries from the order

In `HasseJump.Clique.Biclique`, $k$ is the least undirected Hasse palette and $s$ the largest balanced biclique side, zero for an edgeless graph. The machine receives the numbered order, signed binary weights and queries. The proof alone uses a minimum expression.

| Sources | Argument |
|---|---|
| [CliqueBagJoin](../MathProofs/HasseJump/CliqueBagJoin.lean) and [CliqueBagCut](../MathProofs/HasseJump/CliqueBagCut.lean) | `attach` and `combine` join covered regions with copies of a root bag. At threshold $d=\max(1,s)$, each colour contributes at most $d$ local vertices or at most $d$ outside neighbours. `rim_small` bounds the interface by $kd$. |
| [CliqueBagStep](../MathProofs/HasseJump/CliqueBagStep.lean) and [CliqueBagWidth](../MathProofs/HasseJump/CliqueBagWidth.lean) | Sibling interiors have no cross edge. `step` combines at most three interfaces. `build` follows the expression and `hasse` applies the Gurski–Wanke bound at the least palette. |
| [CliqueBagSide](../MathProofs/HasseJump/CliqueBagSide.lean) | `companions` puts all opposite vertices into a deepest home bag. With $p=k\max(1,s)$, `sandwich` gives $s\le w\le 3p-1$. |
| [CliqueSignedBatch](../MathProofs/HasseJump/CliqueSignedBatch.lean) and [CliqueSignedRead](../MathProofs/HasseJump/CliqueSignedRead.lean) | `ask_value` counts winning required sets in row-major order. `member_iff` checks a full matrix and `valid_iff` checks a binary index. `round_trip` and `output_spec` recover a matrix and a realizing extension. |
| [CountPreparationTime](../MathProofs/HasseJump/CountPreparationTime.lean), [CliqueSignedCost](../MathProofs/HasseJump/CliqueSignedCost.lean) and [CliqueSignedExport](../MathProofs/HasseJump/CliqueSignedExport.lean) | `Targets.post_time` and `prepared_size` charge shared preparation. `signed_fpt` runs a mixed batch. `deliver_time` and `deliver_fpt` also return the packet, charging running time and written size together. `pts_reply` permits reuse. |

Each index represents a distinct optimal required set. Several extensions can realize one set and extra bumps can have negative weights. By `bounded_iff`, a family admits a treewidth bound in the palette exactly when some $h$ bounds the biclique side by $h(k)$. In `palette_time`, one machine and one polynomial degree work for all such $h$. The factor in the bound may depend on $h$. The general palette-only signed bound, efficient generation of the earlier sparse and signed formats and FPT discovery of a minimum expression remain open.

## Tranche 73 drafts

**PARTIAL and UNVERIFIED.** See the [paper labels](../../preprints/hasse-jump-treewidth/README.md#tranche-73-draft), [finite controls](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-73-replays) and [bakkie handoff](../../VERIFY-196.md#tranche-73-checks). The [umbrella](../MathProofs/HasseJump.lean) imports 54 additional modules. The [full audit](../HasseJumpAudit.lean) adds 371 pairs of declaration and axiom queries.

### Exact search from local vertex covers

In `HasseJump.Frontier.Exact.Pairs`, $q$ is the maximum of the minimum vertex cover sizes of the Hasse components. Write $b_L$ for the largest number of retained names in a component at cutoff $L$. The machine computes the retained names directly from the order.

| Sources | Argument |
|---|---|
| [BagPairsRows](../MathProofs/HasseJump/BagPairsRows.lean), [BagPairsForced](../MathProofs/HasseJump/BagPairsForced.lean) and [BagPairsForest](../MathProofs/HasseJump/BagPairsForest.lean) | `leaf_iff` tests all pairs of neighbours, including a repeated neighbour. More than $L$ common neighbours force comparability at width at most $L$. The omitted vertices are independent. `move` makes them all leaves without increasing the width. |
| [BagPairsKeys](../MathProofs/HasseJump/BagPairsKeys.lean), [BagPairsSplit](../MathProofs/HasseJump/BagPairsSplit.lean) and [BagPairsTable](../MathProofs/HasseJump/BagPairsTable.lean) | `located_key` uses the retained names of one component and one extra name. Only the current boundary may need it. `locate_left` keeps the earlier boundary free of moved leaves. `present` proves completeness after enough rounds. |
| [BagPairsMinimum](../MathProofs/HasseJump/BagPairsMinimum.lean), [BagPairsCost](../MathProofs/HasseJump/BagPairsCost.lean) and [BagPairsRun](../MathProofs/HasseJump/BagPairsRun.lean) | `least_eq` gives $\min(w,L+1)$. The time for tests, key construction, all rounds and the final tape is polynomial in $(b_L+2)^{L+1}$ plus input size. |
| [BagPairsGuard](../MathProofs/HasseJump/BagPairsGuard.lean), [BagPairsGuardCost](../MathProofs/HasseJump/BagPairsGuardCost.lean), [BagPairsCover](../MathProofs/HasseJump/BagPairsCover.lean) and [BagPairsRange](../MathProofs/HasseJump/BagPairsRange.lean) | For $L\ge w$, $w\le q\le b_L\le q+Lq^2$. `guarded_exact` at degree $d+1$ covers $w\le K$ or $q\le(w+6)^d$. `preserves_exact` retains the component solver's exact cases at the same degree. |
| [BagPairsTime](../MathProofs/HasseJump/BagPairsTime.lean), [BagPairsBank](../MathProofs/HasseJump/BagPairsBank.lean) and [BagPairsWriter](../MathProofs/HasseJump/BagPairsWriter.lean) | `cover_time` charges exact joint output by $C((q+2)^{73(w+1)}(n+1))^E$. For writing the entire final table, `writer_iff` tests polynomial growth of $(q+1)^{w+1}$ in $(w+2)^{w+1}+n$. `fpt_iff` allows an arbitrary width factor. The lower bounds count every repeated row. |

### Composing decision queries

| Sources | Argument |
|---|---|
| [CountingCalls](../MathProofs/HasseJump/CountingCalls.lean), [CountingShape](../MathProofs/HasseJump/CountingShape.lean) and [CountingCompose](../MathProofs/HasseJump/CountingCompose.lean) | `WeightedCNF.CallTable` bounds generation, occurrences, each target size and parameter, and recovery time plus written output on every reply list. `shape_size_eq` charges $L+2m+1$ for row lengths with $m$ old and $L$ new occurrences. `substitute` preserves the interface. `run` assumes a final FPT decider. |
| [CountingDepthCode](../MathProofs/HasseJump/CountingDepthCode.lean) and [CountingDepth](../MathProofs/HasseJump/CountingDepth.lean) | `DepthTable.substitute` propagates list depth on the tree machine. With final code size polynomial in depth, `written` recovers a `WordTable` for the same list. Intermediate targets may use arbitrary codes. |
| [CountingLeaf](../MathProofs/HasseJump/CountingLeaf.lean) and [CountingLeafCost](../MathProofs/HasseJump/CountingLeafCost.lean) | `Leaf.separation` has a solvable decision target and a prescribed singleton $[2^n]$ of depth one, declared instance size $n+1$ and unary list size $2^n+3$. Other reductions of that source can be cheaper. |
| [CountingClip](../MathProofs/HasseJump/CountingClip.lean) and [CountingNormalize](../MathProofs/HasseJump/CountingNormalize.lean) | `Flat.clip_answer` preserves replies at $\min(j,N^2+1)$. `CallTable.normalize` charges the new list in full in every model. `positions_iff` concerns existence of a list, allowing this change. |
| [JumpStarCalls](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCalls.lean) | With pinned PR #194, `JumpStar.Matrix.sharp_calls` starts at the same position table for every substitution. `sharp_depth` and `sharp_normalized` compose through an arbitrary intermediate target. The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) includes all three. |

### Searching on repeated profiles

In `HasseJump.Clique.Search.Profiles`, $r$ counts different pairs of strict predecessor and successor sets, $D$ counts distinct open undirected Hasse neighbourhoods and $k$ denotes the minimum palette in the chosen mode.

| Sources | Argument |
|---|---|
| [ExpressionQuotient](../MathProofs/HasseJump/ExpressionQuotient.lean), [ExpressionQuotientClasses](../MathProofs/HasseJump/ExpressionQuotientClasses.lean) and [ExpressionQuotientTime](../MathProofs/HasseJump/ExpressionQuotientTime.lean) | First representatives give a surjective projection preserving and reflecting order and covers. `directed_twins` and `class_minimum` give the smallest carrier recovering directed covers. `pts_quotient` and `pts_labels` charge the coded construction. |
| [ExpressionPullback](../MathProofs/HasseJump/ExpressionPullback.lean), [ExpressionTrim](../MathProofs/HasseJump/ExpressionTrim.lean) and [ExpressionClone](../MathProofs/HasseJump/ExpressionClone.lean) | `Pull` follows colours on the support and arcs between members. `representatives` removes at least two instructions per deleted name. `clone_spec` restores each class with same-colour leaves and unions. |
| [ExpressionInflate](../MathProofs/HasseJump/ExpressionInflate.lean), [ExpressionProfileSearch](../MathProofs/HasseJump/ExpressionProfileSearch.lean) and [ExpressionProfileCost](../MathProofs/HasseJump/ExpressionProfileCost.lean) | `inflate_eq` implements cloning in postorder. `shortest` gives the exact increment $2(n-r)$ at any feasible palette. `width_eq`, `discover_spec` and `discover_time` give a shortest named tape at minimum palette in time plus written size polynomial in $(k+1)^r2^{k^2}+n$. |
| [ExpressionProfileQueries](../MathProofs/HasseJump/ExpressionProfileQueries.lean), [ExpressionNeighborhoods](../MathProofs/HasseJump/ExpressionNeighborhoods.lean) and [ExpressionProfileFPT](../MathProofs/HasseJump/ExpressionProfileFPT.lean) | `same_list` uses the expanded order. `report_time` and `indexing_time` cover histograms, optimal lists and requests. `one_bit` gives $D\le r\le 2D$. `discover_fpt` uses $D$ alone. `palette_power` gives palette dependence on families with $(k+1)^r\le g(k)(n+1)^a$. |

### Signed queries by nonnegative endpoints

In `HasseJump.Clique.Active` let $a$ count vertices incident to a nonnegative cover, including a zero magnitude with a negative sign. Selection indices distinguish winning required subsets. An extension realizing one of them may have extra negative bumps.

| Sources | Argument |
|---|---|
| [CountTip](../MathProofs/HasseJump/CountTip.lean), [CountTipCost](../MathProofs/HasseJump/CountTipCost.lean), [SignedKernelNames](../MathProofs/HasseJump/SignedKernelNames.lean) and [SignedKernelOrder](../MathProofs/HasseJump/SignedKernelOrder.lean) | `Targets.nonneg_eq` and `pts_nonneg` expose the existing numerical test. `witness` keeps one inactive intermediate per ordered active pair when available. `size` and `size_le_input` give $m\le\min(n,a+a^2)$. New covers get weight $-1$. |
| [SignedKernelCost](../MathProofs/HasseJump/SignedKernelCost.lean) and [SignedKernelTime](../MathProofs/HasseJump/SignedKernelTime.lean) | `pts_retained` and `pts_reduce` charge witness scans, removal of repetitions and the three reduced arrays. |
| [SignedTransferLegal](../MathProofs/HasseJump/SignedTransferLegal.lean), [SignedTransfer](../MathProofs/HasseJump/SignedTransfer.lean) and [SignedTransferPrefix](../MathProofs/HasseJump/SignedTransferPrefix.lean) | Every winner is legal. `transfer_bij`, `transfer_value` and the three prefix transport lemmas use a score-preserving restriction on legal selections with inverse on its image and a lift for every reduced legal selection. |
| [SignedSpacing](../MathProofs/HasseJump/SignedSpacing.lean), [SignedRestriction](../MathProofs/HasseJump/SignedRestriction.lean), [SignedReturn](../MathProofs/HasseJump/SignedReturn.lean) and [SignedCompression](../MathProofs/HasseJump/SignedCompression.lean) | `along` rules out ties across inactive witnesses. `spacing` inserts all inactive vertices between scaled active levels. `down` and `up` yield `bijection`, `count_eq` and `optimum_eq`. |
| [SignedRoutes](../MathProofs/HasseJump/SignedRoutes.lean), [SignedActivePacket](../MathProofs/HasseJump/SignedActivePacket.lean) and [SignedActiveIndex](../MathProofs/HasseJump/SignedActiveIndex.lean) | `prefix_count` tests the retained square. `reject` checks the full original matrix via restriction and expansion. `round_trip` and `output_spec` recover the full matrix and a realizing list, including for padded valid indices. |
| [SignedRouteCost](../MathProofs/HasseJump/SignedRouteCost.lean), [SignedActiveCost](../MathProofs/HasseJump/SignedActiveCost.lean) and [SignedActiveFPT](../MathProofs/HasseJump/SignedActiveFPT.lean) | `deliver_time` and `deliver_fpt` pay for preparation, reuse and written output in the endpoint parameter. `palette_time` gives a uniform degree on families with $a\le h(k)$, even with unbounded balanced biclique side. |

The unrestricted width-only automatic bound for a single exact tape and the general palette-only bounds for discovery and signed weights remain open. The draft also leaves efficient generation of the earlier sparse and signed formats open.

## Tranche 74 drafts

**PARTIAL and UNVERIFIED.** The [umbrella](../MathProofs/HasseJump.lean) adds 57 modules. The [full audit](../HasseJumpAudit.lean) adds paired declaration and axiom queries for 426 named library exports. The [paper notes](../../preprints/hasse-jump-treewidth/README.md#tranche-74-draft), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-74-replays) and [pending checks](../../VERIFY-196.md#tranche-74-checks) separate the source results from the verification record.

### G1. Exact width across clique cuts

In `HasseJump.Frontier.Exact.Atoms`, write $a_L$ for the largest set of retained vertices whose survivors lie in one component after deletion of any clique. The old pair test decides retention at cutoff $L$. Put $a=a_w$ and $D=(a+2)^{w+1}$ for the true width $w$. The [focused audit](../HasseJumpSolutionAudit.lean) includes all 127 new names and `AtomAudit`.

| Sources | Argument |
|---|---|
| [BagAtomCuts](../MathProofs/HasseJump/BagAtomCuts.lean) [BagAtomRows](../MathProofs/HasseJump/BagAtomRows.lean) [BagAtomSize](../MathProofs/HasseJump/BagAtomSize.lean) | `Together` tests lists of length at most two, including the empty deletion. `seed` takes at most three names. `size_iff` identifies the maximum from the scan, `any_length` covers arbitrary inputs to the inner loop and `mono` controls earlier cutoffs. |
| [BagAtomContact](../MathProofs/HasseJump/BagAtomContact.lean) [BagAtomBridge](../MathProofs/HasseJump/BagAtomBridge.lean) | `local_contact` shrinks a connected component to a smallest connected set still touching every exterior neighbour. Shortcuts inside a clique preserve connectivity on a chosen side. `extend_bag` finds one vertex in that set which fits the old forest with these neighbours. `bridge` combines the two conditions. |
| [BagAtomKeys](../MathProofs/HasseJump/BagAtomKeys.lean) [BagAtomSplit](../MathProofs/HasseJump/BagAtomSplit.lean) [BagAtomTable](../MathProofs/HasseJump/BagAtomTable.lean) [BagAtomMinimum](../MathProofs/HasseJump/BagAtomMinimum.lean) | `frame_key` uses independent seeds and extra names for both boundaries. `entrance` puts exactly the exterior neighbours and the chosen vertex on the left boundary. `present` uses strictly smaller interiors. `passes` works even at trial $\min(w,a_L)$ when $L\ge w$, so $w\le a_L$. |
| [BagAtomCost](../MathProofs/HasseJump/BagAtomCost.lean) [BagAtomRun](../MathProofs/HasseJump/BagAtomRun.lean) [BagAtomScan](../MathProofs/HasseJump/BagAtomScan.lean) [BagAtomTime](../MathProofs/HasseJump/BagAtomTime.lean) | `cutoff_time` charges generation and all rounds. `scan_eq` stops at $w$ with a different cutoff per trial. `automaticJoint_spec` and `automaticJoint_time` give an optimal list, the separator guess and an exact tape of $2n+1$ records in time polynomial in $D+n$. `fpt_atom` parameterizes the machine by $a$. |
| [BagAtomGuard](../MathProofs/HasseJump/BagAtomGuard.lean) [BagAtomGuardCost](../MathProofs/HasseJump/BagAtomGuardCost.lean) [BagAtomRange](../MathProofs/HasseJump/BagAtomRange.lean) | `check_iff` uses repeated division. The largest affordable cutoff defaults to zero. Both the new and the fallback computations are charged. At degree $d+1$, `exact_range` covers $w\le K$, $q\le(w+6)^d$ or $a+2\le(w+6)^{d+1}$ for maximum component cover number $q$. |
| [BagAtomBank](../MathProofs/HasseJump/BagAtomBank.lean) [BagAtomWriter](../MathProofs/HasseJump/BagAtomWriter.lean) | `final_wide` uses the product of the two word counts. `writer_iff` and `uniform_iff` characterize writing all final cells within a polynomial in $(w+2)^{w+1}+n$ by a uniform test degree. `fpt_iff` allows $D\le f(w)(n+1)^e$. Only sufficiency carries over to finding one witness. |

### G2. Distinct position questions

The main namespace is `HasseJump.CountingPosition.Paired`. The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) includes the 66 library names, three joint theorems and `DistinctPositionAudit`. The companion pin stays fixed.

| Sources | Argument |
|---|---|
| [CountingPairBound](../MathProofs/HasseJump/CountingPairBound.lean) [CountingPairWidth](../MathProofs/HasseJump/CountingPairWidth.lean) [CountingPairSharp](../MathProofs/HasseJump/CountingPairSharp.lean) | `even_size` and `count_bound` use packed positions on all promised orders. `attains` uses independent pairs at parameter zero. `least_width` gives the bit length of $m!$ for $2m$ vertices. `pts_span` uses the bounded binary writer. |
| [CountingPairKeys](../MathProofs/HasseJump/CountingPairKeys.lean) [CountingPairPlan](../MathProofs/HasseJump/CountingPairPlan.lean) [CountingPairCost](../MathProofs/HasseJump/CountingPairCost.lean) | `bank` keeps the last relevant position for each key of size, numbered order matrix and digit. `bank_clip` permits clipping before scanning without changing this sublist. `scatter_correct` restores the original replies. `scatter_time` depends only on the written plan, allowing arbitrary Boolean replies. |
| [CountingPairTable](../MathProofs/HasseJump/CountingPairTable.lean) [CountingPairTotals](../MathProofs/HasseJump/CountingPairTotals.lean) | `WordTable.distinct_positions` and `CallTable.distinct_positions` in `HasseJump.WeightedCNF` charge the retained questions and decoding. `batch_length` and `batch_size` sum over distinct numbered orders. |
| [CountingPairRestricted](../MathProofs/HasseJump/CountingPairRestricted.lean) [CountingPairPromise](../MathProofs/HasseJump/CountingPairPromise.lean) | The new target measures size by vertex count alone. `negative` supplies a fixed no-instance for omitted positions. `restricted_iff` gives equivalence with the exact counter and `erase_certified` recovers the retained list. |
| [JumpStarDistinct](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarDistinct.lean) | `JumpStar.Matrix.sharp_distinct` gives the full interval per numbered order. `sharp_distinct_return` treats a composition back to positions. `sharp_restricted` gives a reduction to the restricted target. FPT execution remains conditional on decision. |

### G4. Component expressions

In `HasseJump.Clique.Search.Parts`, $r_i,k_i$ denote the profile count and least palette of the component indexed by $i$. Empty indices have $r_i=0,k_i=1$. Put $B=\max(\{2\}\cup\{(k_i+1)^{r_i}2^{k_i^2}\})$. There are 115 named exports and `AssemblyAudit`.

| Sources | Argument |
|---|---|
| [ExpressionParts](../MathProofs/HasseJump/ExpressionParts.lean) [ExpressionEmbed](../MathProofs/HasseJump/ExpressionEmbed.lean) [ExpressionAssembly](../MathProofs/HasseJump/ExpressionAssembly.lean) | `covers` proves restriction preserves the Hasse relation. `redirect_eq` changes the leaf name and preserves colour operands. `palette_eq` and `assemble_spec` obtain the global minimum by taking the maximum local palette, with default one. |
| [ExpressionAssemblyCost](../MathProofs/HasseJump/ExpressionAssemblyCost.lean) [ExpressionAssemblyTime](../MathProofs/HasseJump/ExpressionAssemblyTime.lean) [ExpressionAssemblySize](../MathProofs/HasseJump/ExpressionAssemblySize.lean) | `assemble_time` includes all calls, name recovery and the output size in a polynomial in $B+n$. `witness_length` gives at most $(\min(n,2D_*)+5)n+1$ instructions, where $D_*$ is the maximum number of open undirected neighbourhoods in a component. |
| [ExpressionAssemblyFPT](../MathProofs/HasseJump/ExpressionAssemblyFPT.lean) [ExpressionAssemblyQueries](../MathProofs/HasseJump/ExpressionAssemblyQueries.lean) | `assemble_fpt` uses $D_*$. `report_time` and `indexing_time` pay for orientation and compilation in the undirected case. `same_list` keeps the indexed representative on the original vertices. |
| [ExpressionAssemblyRows](../MathProofs/HasseJump/ExpressionAssemblyRows.lean) [ExpressionAssemblyWriter](../MathProofs/HasseJump/ExpressionAssemblyWriter.lean) [ExpressionChain](../MathProofs/HasseJump/ExpressionChain.lean) [ExpressionChainWriter](../MathProofs/HasseJump/ExpressionChainWriter.lean) | `writer_iff` characterizes FPT emission of the explicit key lists on the tree machine by $\max_i(k_i+1)^{r_i}\le g(k)(n+1)^e$. `chain_width` and `no_writer` rule this out on chains in either mode. The cost of finding just one least-palette expression remains open in $k$ alone. |

### G4. Signed intervals

The 118 named exports in `HasseJump.Clique.Active.Interval` preserve the original coordinates for all queries. `IntervalAudit` includes a chain with negative weights and signed zero.

| Sources | Argument |
|---|---|
| [SignedIntervalOrder](../MathProofs/HasseJump/SignedIntervalOrder.lean) [SignedIntervalWeights](../MathProofs/HasseJump/SignedIntervalWeights.lean) [SignedIntervalWinners](../MathProofs/HasseJump/SignedIntervalWinners.lean) | `keep` requires active lower, upper and interval witnesses. `touched` gives a vertex cover by active endpoints. `mask` assigns weight $-1$ to former noncovers. `winners_eq` and `optimum_eq` preserve the full winning set and value. |
| [SignedIntervalCursor](../MathProofs/HasseJump/SignedIntervalCursor.lean) [SignedIntervalPacket](../MathProofs/HasseJump/SignedIntervalPacket.lean) | `index_same` and `reply_same` include rejections, padded indices and the realizing extension. The numerical template may come from the thinned order. Decoding always uses the original order. |
| [SignedIntervalProbe](../MathProofs/HasseJump/SignedIntervalProbe.lean) [SignedIntervalCost](../MathProofs/HasseJump/SignedIntervalCost.lean) [SignedIntervalProbeCost](../MathProofs/HasseJump/SignedIntervalProbeCost.lean) [SignedIntervalBudget](../MathProofs/HasseJump/SignedIntervalBudget.lean) [SignedIntervalTime](../MathProofs/HasseJump/SignedIntervalTime.lean) | `stop_eq` uses the earlier first success with ties going to the original order. For the smaller width $u$, `chosen_width` gives $5(u+1)$ and `factor_le` absorbs compilation into a fixed power of $(u+2)^{73(u+1)}$. `deliver_cost` charges the packet and batch replies. |
| [SignedIntervalClasses](../MathProofs/HasseJump/SignedIntervalClasses.lean) [SignedIntervalWidth](../MathProofs/HasseJump/SignedIntervalWidth.lean) [SignedIntervalFPT](../MathProofs/HasseJump/SignedIntervalFPT.lean) | `one_class` and `width_le` bound $u$ by the largest active comparability component. `deliver_fpt` uses $u$. `palette_time` allows a different choice of original biclique side or active class bound on each input. |
| [SignedIntervalProfiles](../MathProofs/HasseJump/SignedIntervalProfiles.lean) [SignedIntervalCuts](../MathProofs/HasseJump/SignedIntervalCuts.lean) [SignedIntervalBags](../MathProofs/HasseJump/SignedIntervalBags.lean) [SignedIntervalSide](../MathProofs/HasseJump/SignedIntervalSide.lean) | `generator_path`, `cut_twins` and `cut_grow` transport the cut conditions through two profile refinements. `width_thin` uses these cuts to obtain bags. For original palette $k$ and smaller biclique side $b$, `bounded_iff` equates bounding $u$ by a function of $k$ with bounding $b$ that way. `side_fpt` gives the unconditional parameter $k+b$. The construction does not emit a new Hasse expression. |

## Tranche 75 drafts

**PARTIAL and UNVERIFIED.** These 25 modules address G4. The [full audit](../HasseJumpAudit.lean) adds 177 paired declaration and axiom queries, seven examples and two execution blocks. The [paper](../../preprints/hasse-jump-treewidth/README.md#tranche-75-draft) gives the arguments and the [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-75-replays) test finite instances. The [bakkie handoff](../../VERIFY-196.md#tranche-75-checks) lists pending checks.

### G4. Signed queries inside strong components

Use `HasseJump.Clique.Active.Strata` for the first row and `HasseJump.Clique.Active.Scc` for the computed partition. These supply three and 84 named exports respectively. Two earlier cursor lemmas are now public. Let $Q$ be the original order $P$ restricted to comparisons within strong components and $Q'$ its interval thinning. Use $u_*,b_*$ for the smaller Hasse width and smaller balanced biclique side of $Q,Q'$.

| Sources | Proof obligation |
|---|---|
| [SignedStrata](../MathProofs/HasseJump/SignedStrata.lean) | For monotone layers tied on every nonnegative cover, `internal` identifies the remaining covers. `legal` lifts local ranks by spacing consecutive layers. `winners_eq` preserves all winning selections. |
| [SignedSccGraph](../MathProofs/HasseJump/SignedSccGraph.lean) [SignedSccReach](../MathProofs/HasseJump/SignedSccReach.lean) [SignedSccCost](../MathProofs/HasseJump/SignedSccCost.lean) | `reaches_iff` uses loops, all strict comparisons and reverse steps on usable covers. `past_strict` proves strict growth of the predecessor count on leaving a component. `same_iff` separates components by that count and their greatest name. `pts_label` charges the computation. |
| [SignedSccMinimal](../MathProofs/HasseJump/SignedSccMinimal.lean) [SignedSccOrder](../MathProofs/HasseJump/SignedSccOrder.lean) | `forced_iff` identifies equality under every admissible labelling with equality of the computed labels. `active_iff_cut`, `legal_iff`, `winners_eq` and `optimum_eq` specialize the reduction to coded signed inputs, including signed zero. |
| [SignedIntervalCursor](../MathProofs/HasseJump/SignedIntervalCursor.lean) [SignedSccPacket](../MathProofs/HasseJump/SignedSccPacket.lean) | Use `Interval.equal_word` for fixed-length binary counts and `Interval.cursor_steps` for both index walks. `count_same`, `index_same` and `reply_same` keep the full square, the original decoder and all rejection checks. Only the numerical template comes from the cut. |
| [SignedSccTime](../MathProofs/HasseJump/SignedSccTime.lean) | `pts_cut` charges the order reconstruction. `deliver_cost`, `deliver_time` and `deliver_fpt` include packet and reply sizes, even if local replies are computed and discarded. The allowance is $(u_*+2)^{73(u_*+1)}$. |
| [SignedSccThin](../MathProofs/HasseJump/SignedSccThin.lean) [SignedSccWidth](../MathProofs/HasseJump/SignedSccWidth.lean) | `between` and `across_iff` transport intermediate vertices and active witnesses. `thin_cover` proves Hasse edge inclusion for the second probe. `improves` compares both minima with the original probes. `population_bound` bounds $u_*$ by the largest number of active vertices in one strong component. |
| [SignedSccOptimal](../MathProofs/HasseJump/SignedSccOptimal.lean) | `same_split` and `absorbs` show that a preliminary admissible cut preserves the final partition and the cut order. `minimizes` and `attains` give simultaneous minima over those labellings for both structural parameters. |
| [SignedSccPalette](../MathProofs/HasseJump/SignedSccPalette.lean) [SignedSccSide](../MathProofs/HasseJump/SignedSccSide.lean) | `local_target` and `palette_le` restrict expressions to induced components before reassembly in either mode. `side_bound` and `bounded_iff` compare $u_*,b_*$ at original least undirected palette $k$. `side_time` and `side_fpt` give one machine for all side bounds and FPT cost in $k+b_*$. |

### G4. Generating an expression from the numbering

The 55 named exports in `HasseJump.Clique.Search.Band` use the maximum cover distance $B$ after keeping the $r$ first representatives of distinct directed order profiles. Vertex numbers may run in either direction along a cover.

| Sources | Proof obligation |
|---|---|
| [ExpressionBand](../MathProofs/HasseJump/ExpressionBand.lean) [ExpressionBandTape](../MathProofs/HasseJump/ExpressionBandTape.lean) | `spread_le_iff`, `windows` and `supports` give overlapping intervals for every cover and distinct residues on overlapping intervals. `program_spec` and `discover_spec` construct the tape and restore all leaves. `width_le` gives $B+2$ colours in either reading. |
| [ExpressionBandCost](../MathProofs/HasseJump/ExpressionBandCost.lean) [ExpressionBandSize](../MathProofs/HasseJump/ExpressionBandSize.lean) | `pts_discover` charges the complete construction. `program_linear` counts at most $B$ earlier neighbours per introduction. `discover_linear` bounds the expanded length by $2n+(B+1)r+1$. |
| [ExpressionBandQueries](../MathProofs/HasseJump/ExpressionBandQueries.lean) [ExpressionBandTime](../MathProofs/HasseJump/ExpressionBandTime.lean) | `conditioned_spec`, `same_walk`, `vertices_eq` and `report_spec` identify conditioned counts, both valid-column walks, indexed representatives, feasible counts by size and the jump number. `report_time` and `indexing_time` charge the directed compiler at $B+2$ and $B+4$ colours and include request sizes. |
| [ExpressionBandRange](../MathProofs/HasseJump/ExpressionBandRange.lean) | `band_le_spread` shows that compression cannot increase cover distance. `layers_band` and `chain_band` give $B\le1$ on consecutively numbered layers. `family_time` and `chain_separation` place the report within the palette bound on such chains even when writing all local keys exceeds it. |

### G4. A polynomial decision for each threshold through two

The 33 named exports in `HasseJump.Clique.Search.Two` use fixed $L\ge4,e\ge0$. Write $R$ for the maximum local profile count, with default zero, and $H(r)=(r+2)^r2^{(r+1)^2}$.

| Sources | Proof obligation |
|---|---|
| [ExpressionTwoPath](../MathProofs/HasseJump/ExpressionTwoPath.lean) [ExpressionTwoComponents](../MathProofs/HasseJump/ExpressionTwoComponents.lean) | `no_path` excludes induced paths on four vertices at palette two. Triangle freeness gives `two_steps`, equality of neighbourhoods after two edges. One orientation bit gives `local_profiles`, at most four order profiles in a component. |
| [ExpressionTwoGuard](../MathProofs/HasseJump/ExpressionTwoGuard.lean) | `small` covers both modes. `peak_le` bounds the assembly parameter by $H(R)$. `test_iff` checks $H(R)\le H(L)(n+1)^e$ by repeated division. `allowed` bounds the exact branch even when given the empty order on failure. |
| [ExpressionTwoExact](../MathProofs/HasseJump/ExpressionTwoExact.lean) [ExpressionTwoCost](../MathProofs/HasseJump/ExpressionTwoCost.lean) | `discover_spec` gives a valid tape. `truncated` identifies the output and least palettes after taking the minimum with three. `accepts_iff` decides thresholds through two. `exact_of_test` and `exact_of_band` give exactness on success or $B\le1$. `pts_exact_branch`, `pts_discover` and `pts_accepts` charge both branches for fixed constants. |

The signed minima are specific to the admissible cuts. The distance bound depends on the supplied numbering. Neither result supplies the general FPT bound in the least palette alone for signed batches or for discovery of a minimum palette.

## Tranche 76 drafts

**PARTIAL and UNVERIFIED.** The [paper](../../preprints/hasse-jump-treewidth/README.md#tranche-76-draft) and [grid replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-76-replays) cover the new G4 argument. The [audit](../HasseJumpAudit.lean) has 158 new paired queries, seven examples and one execution block. See the [build handoff](../../VERIFY-196.md#tranche-76-checks). All names below are in `HasseJump.Clique.Grid`.

### G4. What a weighted query reveals

For a graph on $n$ vertices and clique size $q$, put $m=q^2+2q$. The order has $2m(n+1)$ vertices independent of the graph edges. Both Hasse palettes are at most $4m+1$. The arbitrary input weights carry the edge relation. With the last value disabled, score $m$ decides Clique. Enabling it makes $m$ a known optimum and yields one winner per clique plus one if $q>0$. The zero-based index test and the counting correction both use this offset. The proof applies with zero penalties as well as with strictly negative penalties.

| Sources | Proof obligation |
|---|---|
| [GridBlocks](../MathProofs/HasseJump/GridBlocks.lean) [GridBoard](../MathProofs/HasseJump/GridBoard.lean) | `cases_block` covers the three number ranges. `incidences` and `boardEquiv` identify compatible endpoint assignments with one word on the grid. The diagonal identifies the row and column words. |
| [GridClique](../MathProofs/HasseJump/GridClique.lean) [GridPadding](../MathProofs/HasseJump/GridPadding.lean) | `ordinary` reads the symmetrized graph, `forget_bijective` enforces one increasing word per clique, and `word_count` treats the sentinel and the empty word separately. |
| [GridScoreBound](../MathProofs/HasseJump/GridScoreBound.lean) [GridScoreRead](../MathProofs/HasseJump/GridScoreRead.lean) | `rectangle` rules out different selected pairs with both opposite corners present. `score_bound` charges one paid pair per block. `decode_quota` uses every block and recovers consistent values from a full selection. |
| [GridScoreBuild](../MathProofs/HasseJump/GridScoreBuild.lean) [GridScore](../MathProofs/HasseJump/GridScore.lean) | `encode_quota` ties selected endpoints at a common block rank and places unused vertices outside. `quota_iff`, `optimum_iff` and `winner_quota` cover the threshold, optimum and each winning matrix. |
| [GridSaturation](../MathProofs/HasseJump/GridSaturation.lean) [GridScoreCount](../MathProofs/HasseJump/GridScoreCount.lean) | `saturated` tests a proposed extra pair against one or the other endpoint block. `exact_bumps` applies the test to the full realized set. `winner_count` counts compatible assignments bijectively even when other pairs are free. |
| [GridPalette](../MathProofs/HasseJump/GridPalette.lean) [GridOrder](../MathProofs/HasseJump/GridOrder.lean) | `palette` groups vertices by value, distinguishing old and new vertices on each shore in every block. `joint`, `short`, `wiring` and `widths` specialize this to numbered height-two orders and both palette minima. |
| [GridQuery](../MathProofs/HasseJump/GridQuery.lean) [GridCorrect](../MathProofs/HasseJump/GridCorrect.lean) | `weight_eq` reads the encoded sign and magnitude, `threshold` tests for a clique, and `weighted_extension` treats actual bumps with nonnegative weights. `known`, `full_count` and `empty_prefix` address padded instances and the original prefix interface. |
| [GridCost](../MathProofs/HasseJump/GridCost.lean) [GridReduction](../MathProofs/HasseJump/GridReduction.lean) | `pts_query` charges all three matrices from the graph code. `hard_score` concerns threshold decision. `hard_count` gives a parsimonious reduction to the number of winners after skipping a specified initial segment. On the image the skip is zero or one. |
| [GridCounter](../MathProofs/HasseJump/GridCounter.lean) [GridValue](../MathProofs/HasseJump/GridValue.lean) | `pull_exact` and `pull_binary` use one whole count, including the cost of decoding and subtraction. `ceiling` bounds the comparison even on negative instances, `collapse_value` uses only the optimum and `actual` identifies the full bump set of each padded winner. |
| [GridFlag](../MathProofs/HasseJump/GridFlag.lean) [GridConsequence](../MathProofs/HasseJump/GridConsequence.lean) | `flag_iff` asks for one zero-based index. `hard_flag` and `collapse` transfer the result to the existing signed batch function. `flag_time` uses constant-cost projections and a lookup at zero, with no size assumption on the remaining replies. |

The palette bound is structural. The reductions start from a graph and supply the order and weights. They do not charge supplying an expression to the target. The unweighted queries and general minimum-palette discovery are separate questions. The decision reductions give an implication to W[1] tractability, with no separation assumption in their proofs.

## Tranche 77 drafts

**PARTIAL and UNVERIFIED.** See the [preprint](../../preprints/hasse-jump-treewidth/README.md#tranche-77-draft), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-77-replays) and [handoff](../../VERIFY-196.md#tranche-77-checks). The [focused audit](../HasseJumpSolutionAudit.lean) adds the 45 incident-cover declarations and four examples. The [full audit](../HasseJumpAudit.lean) adds those and 178 palette declarations, with 12 new examples and two execution blocks in total.

### G1. Incident covers and exact width

Use the namespace `HasseJump.Frontier.Exact.Atoms.Incident`. Write $h$ for `number P`, $w$ for Hasse treewidth, $a_L$ for the largest retained inseparable set at cutoff $L$, $D=(a_w+2)^{w+1}$ and $J=(h+2)^{w+1}$. The cover of a set must meet edges leaving it. It can select exterior vertices.

| Sources | Proof obligation |
|---|---|
| [BagAtomLocalCover](../MathProofs/HasseJump/BagAtomLocalCover.lean) | `spec` gives a cover of size at most $h$ for every inseparable set. `le_component` compares with the largest component cover number. `largest_bound` gives $a_L\le h+Lh^2$. `exact_range` gives exactness of the guarded report at degree $d+1$ when $w\le K$ or $h\le(w+6)^d$. |
| [BagAtomLocalReach](../MathProofs/HasseJump/BagAtomLocalReach.lean) | `exits` and `reroute` connect surviving neighbours of an omitted vertex even after its deletion. `number_bound` gives $h\le\max(2,a_L)$ for $L\ge\max(2,w)$. `le_population` removes the floor when $L=w\ge2$. |
| [BagAtomLocalHull](../MathProofs/HasseJump/BagAtomLocalHull.lean) [BagAtomLocalContact](../MathProofs/HasseJump/BagAtomLocalContact.lean) | `Ready` requires an inseparable boundary and an incident cover that misses at most one member. `tight_exists` handles extensions sharing a survivor after every deletion. `prepare` permits inheritance or replacement. `joint_contact` and `advance` select a vertex preserving the invariant. |
| [BagAtomLocalWidth](../MathProofs/HasseJump/BagAtomLocalWidth.lean) | `divide` separates a connected piece from the remaining vertices. `witness` recurses with the new boundary on one side and the old one on the other. `width_le_number` obtains $w\le h$ from the empty boundary. |
| [BagAtomLocalCost](../MathProofs/HasseJump/BagAtomLocalCost.lean) | `demand_le` and `measure_le` give $D\le J^3$ and $J\le D+(n+2)^2$. `uniform_iff`, `writer_iff` and `fpt_iff` transfer the guard and full output criteria. `cover_time` and `fpt` charge the exact joint computation from the order in time $C((h+2)^{219(w+1)}(n+1))^E$. |

The proof of the width bound constructs a witness by existence. The cost theorem reuses the automatic solver. It requires no cover oracle. The unrestricted automatic bound for a single exact-width tape remains open.

### G4. Two counts at a cut

Use `HasseJump.Clique.Search.Cuts`. At a node count pairs of directed outside neighbourhoods. A plan charges each node separately and the children of each fork jointly. A term is separated when the colours occupied at each fork are disjoint across the two children.

| Sources | Proof obligation |
|---|---|
| [ExpressionCutPlan](../MathProofs/HasseJump/ExpressionCutPlan.lean) [ExpressionCutSeparate](../MathProofs/HasseJump/ExpressionCutSeparate.lean) | `necessary` takes any $k$-term to budgets $(k,2k)$. `separate_plan` gives $(k,k)$ under separation. Empty children can be dropped. |
| [ExpressionCutNames](../MathProofs/HasseJump/ExpressionCutNames.lean) [ExpressionCutJoin](../MathProofs/HasseJump/ExpressionCutJoin.lean) | `siblings` allocates temporary names. `align` extends one representative per parent class to a permutation. `Banks.rectangle` realizes exactly the cross edges with at most $b^2$ links. |
| [ExpressionCutBuild](../MathProofs/HasseJump/ExpressionCutBuild.lean) [ExpressionCutExact](../MathProofs/HasseJump/ExpressionCutExact.lean) | `Plan.draw` realizes prescribed output names using an idempotent paint map. `Plan.present` gives at most $\max(1,n(b^2+b+2)-(b^2+b+1))$ nodes. `exact_iff` characterizes separated terms and `doubling` converts unrestricted existence to separated existence. |
| [ExpressionCutTable](../MathProofs/HasseJump/ExpressionCutTable.lean) [ExpressionCutMinimum](../MathProofs/HasseJump/ExpressionCutMinimum.lean) [ExpressionCutBounds](../MathProofs/HasseJump/ExpressionCutBounds.lean) | `table_iff` identifies success after more rounds than the support size. `choices` counts $3^n$ potential splits per round. `single_spec` and `paired_spec` give both minima. `interval` brackets the ordinary minimum within a factor of two. `optimal` gives a short term at the separated minimum. `accepts_iff` leaves the exact test only on the half-open interval. |
| [ExpressionCutRows](../MathProofs/HasseJump/ExpressionCutRows.lean) [ExpressionCutMasks](../MathProofs/HasseJump/ExpressionCutMasks.lean) [ExpressionCutRun](../MathProofs/HasseJump/ExpressionCutRun.lean) | In `Numeric`, `count_eq` reads both exterior lists from the Hasse matrix. `parts` and `select` split canonical lists. `run_iff` identifies each round with the set recurrence, including incomplete rounds. `probe_eq` gives the final Boolean test. |
| [ExpressionCutCost](../MathProofs/HasseJump/ExpressionCutCost.lean) [ExpressionCutTime](../MathProofs/HasseJump/ExpressionCutTime.lean) | `Numeric.run_size` bounds the list accumulator despite repeated masks. `Numeric.pts_test` pays for a trial with padding. `Numeric.time` computes both numbers from the order alone in time polynomial in $2^n+n$. |
| [ExpressionCutLocal](../MathProofs/HasseJump/ExpressionCutLocal.lean) [ExpressionCutLocalTime](../MathProofs/HasseJump/ExpressionCutLocalTime.lean) [ExpressionCutFamily](../MathProofs/HasseJump/ExpressionCutFamily.lean) | `Local.contains` transfers both inequalities via the ordinary palette on component quotients. `Local.spec` intersects with the earlier polynomial cutoff and `Local.exact_small` identifies both endpoints through two. `Local.time` is polynomial in $2^R+n$ for $R$ the maximum local profile count. `Local.fits_iff` and `Local.by_palette` give the family bound when $R\le f(k)+e\lfloor\log_2(n+1)\rfloor$. `Local.writer_iff` characterizes this condition for writing the $3^R$ masks of a largest quotient on the tree machine. |

Only the uncompressed upper bound is identified with the separated minimum. The charged outputs are numerical. The draft uses choice to realize the term. The output-depth argument concerns the entire mask list.

### G4. Height at most two

Use `HasseJump.Clique.Flat`. A nonempty rectangle at a link has a single orientation, since two opposing pairs would force a directed two-step walk using a cross edge.

| Sources | Proof obligation |
|---|---|
| [FlatLinks](../MathProofs/HasseJump/FlatLinks.lean) [FlatPalette](../MathProofs/HasseJump/FlatPalette.lean) | `link_safe` justifies swapping the operands even for redundant links. `separated` records preserved disjointness. `shallow` excludes a directed two-step walk. `length_iff`, `equal_width` and `shortest` transfer the length constraint, palette optimum and shortest witnesses. |
| [FlatCuts](../MathProofs/HasseJump/FlatCuts.lean) | `row_iff` and `equal_load` give the same outside classes. `equal_table` applies even at insufficient fuel. `equal_lower` and `equal_upper` identify the numerical endpoints. |
| [FlatTape](../MathProofs/HasseJump/FlatTape.lean) [FlatCost](../MathProofs/HasseJump/FlatCost.lean) | `flip_eq` checks the reversed rectangle on the top frame. `scan` and `translated` produce exactly one instruction per input instruction. `pts_translate` charges the raw transformation. |
| [FlatQueries](../MathProofs/HasseJump/FlatQueries.lean) [FlatQueryTime](../MathProofs/HasseJump/FlatQueryTime.lean) | `same_walk` compares with the earlier orientation for every valid column. `vertices_eq` identifies the returned representative. `report_spec` gives the histogram, optimum and first list. `report_time` uses the compiler allowance at $k$ and `index_time` at $k+2$. `fpt` covers all five supplied-tape operations. |

These results leave general minimum-palette discovery in fixed-parameter time and polynomial generation of the earlier sparse and signed packets for each fixed palette open. G2 still needs the joint audit against pinned PR #194.

## Tranche 78 drafts

**PARTIAL and UNVERIFIED.** See the [preprint](../../preprints/hasse-jump-treewidth/README.md#tranche-78-draft), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-78-replays) and [handoff](../../VERIFY-196.md#tranche-78-checks). The [umbrella](../MathProofs/HasseJump.lean) imports 33 new modules. The [full audit](../HasseJumpAudit.lean) adds `SaturationAudit` with 242 pairs of declaration and axiom queries, seven examples and two execution blocks. Neither the focused audit nor the joint audit imports the new palette modules.

### G4. Discovery without enumerating future matrices

Use `HasseJump.Clique.Search.Saturated` unless otherwise indicated. For a trial palette $a$ write $H=n^2+3n+1$ and $V=(a+1)^n$. The target is loopless and, in the undirected mode, symmetric. At a union the two children may share occupied colours.

| Sources | Proof obligation |
|---|---|
| [ExpressionSaturate](../MathProofs/HasseJump/ExpressionSaturate.lean) | `complete` adds all safe ordered rectangles of distinct colours and obtains exactly the induced graph. `reuse` shows that a replacement with this graph and the same partial colouring passes every previously compatible future. |
| [ExpressionSaturateTable](../MathProofs/HasseJump/ExpressionSaturateTable.lean) [ExpressionSaturateExact](../MathProofs/HasseJump/ExpressionSaturateExact.lean) | `store` caps the result at $(1+a^2)H$. In `simulate` the future is an induction parameter. `attain` compares against each witness at the trial palette and `exact_iff` decides existence. |
| [ExpressionRows](../MathProofs/HasseJump/ExpressionRows.lean) [ExpressionRowsCost](../MathProofs/HasseJump/ExpressionRowsCost.lean) | `Coded.paintRows` and `Coded.paintKey` expose just the colouring field. `shade_first` reads the digit. `paintRows_length` and `pts_paintRows` count and generate these rows without the matrix field. |
| [ExpressionSaturateLinks](../MathProofs/HasseJump/ExpressionSaturateLinks.lean) [ExpressionSaturateRun](../MathProofs/HasseJump/ExpressionSaturateRun.lean) | `Numeric.allowed_eq` checks all ordered vertex pairs. `append_eq` accounts for the reversed postorder link block. `run_eq` and `trial_eq` reproduce the actual lists and the first shortest tie rule. |
| [ExpressionSaturateCost](../MathProofs/HasseJump/ExpressionSaturateCost.lean) [ExpressionSaturateTrial](../MathProofs/HasseJump/ExpressionSaturateTrial.lean) | `Numeric.pts_step` charges a round. `run_size` bounds every intermediate bank. `trial_time` uses a single power pad for $V$ and includes writing the result. |
| [ExpressionSaturateMinimum](../MathProofs/HasseJump/ExpressionSaturateMinimum.lean) [ExpressionSaturateTime](../MathProofs/HasseJump/ExpressionSaturateTime.lean) | `wins_iff` and `winner_eq` make the stopping palette the unrestricted minimum $k$. `spec` bounds witness length by $(1+k^2)$ times the shortest. `time` charges the scan and final tape in a polynomial in $(k+1)^n+n$. |

### G4. Polynomial certification

Use `HasseJump.Clique.Search.Woods`. The forest predicate is `ForestAfter (HasseAdj p.code.rel) ∅`. The order profiles compare both strict successor and strict predecessor sets.

| Sources | Proof obligation |
|---|---|
| [ExpressionForestPeelRows](../MathProofs/HasseJump/ExpressionForestPeelRows.lean) [ExpressionForestPeelProof](../MathProofs/HasseJump/ExpressionForestPeelProof.lean) [ExpressionForestPeel](../MathProofs/HasseJump/ExpressionForestPeel.lean) | `leaf_iff` uses the original covers on surviving names. `suffix` gives a distinct list in which each vertex has at most one later neighbour. `passes_iff` characterizes forests. `pts_order` and `pts_passes` also cover early failure. |
| [ExpressionForestTwig](../MathProofs/HasseJump/ExpressionForestTwig.lean) [ExpressionForestGraft](../MathProofs/HasseJump/ExpressionForestGraft.lean) | `Quiet` requires all original leaf colours to be one. No paint starts at zero and neither endpoint of a link is zero. `twig_spec` and `graft_spec` preserve the old graph and colours and add exactly the requested contact in five extra instructions. |
| [ExpressionForestTape](../MathProofs/HasseJump/ExpressionForestTape.lean) [ExpressionForestRebuild](../MathProofs/HasseJump/ExpressionForestRebuild.lean) [ExpressionForestCost](../MathProofs/HasseJump/ExpressionForestCost.lean) | `expand_eq` implements grafting in postorder. `near_one` finds the parent in the restored list. `Built.isolate`, `Built.attach` and `rebuild` prove the invariant for every sparse suffix. `build_size` and `pts_build` bound the reverse fold. |
| [ExpressionForestProfiles](../MathProofs/HasseJump/ExpressionForestProfiles.lean) [ExpressionForestExact](../MathProofs/HasseJump/ExpressionForestExact.lean) | `forest_eligible` passes to representatives. `forest_spec` expands the quotient and bounds the common three-colour tape by $5n+1$. `minimum` combines this with `Two.truncated`. `pts_ready` and `pts_choose` bound certificate testing and tape production. |

### G4. Component search, query costs and a lower bound for explicit lists

Use `HasseJump.Clique.Search.Saturated.Local`. Let $k_i$ be the local minimum. The requested size $s_i$ is zero when the fixed budget test succeeds or the quotient is a forest, and equals the local profile count otherwise. Both $W=\max_i(k_i+1)^{s_i}$ and $s=\max_i s_i$ default to zero. There are $n$ indices including unused ones.

| Sources | Proof obligation |
|---|---|
| [ExpressionSaturateLocal](../MathProofs/HasseJump/ExpressionSaturateLocal.lean) [ExpressionSaturateAssembly](../MathProofs/HasseJump/ExpressionSaturateAssembly.lean) | `work_eq` computes the cost of each request. `solve_spec` restores the copies or uses the shortcut. `piece_width`, `colours_eq` and `spec` give a named minimum-palette presentation of the full order. |
| [ExpressionSaturatePeak](../MathProofs/HasseJump/ExpressionSaturatePeak.lean) [ExpressionSaturateForest](../MathProofs/HasseJump/ExpressionSaturateForest.lean) | `collect` and `time` give time plus written size polynomial in $W+n$. `residual_bound` and `fpt` use $W\le(s+2)^s$. `eligible_part` embeds local representatives into the global quotient. `on_eligible` gives a polynomial bound and `chain_peak` gives $W\le1$ on chains. |
| [ExpressionSaturateRows](../MathProofs/HasseJump/ExpressionSaturateRows.lean) [ExpressionSaturateWriter](../MathProofs/HasseJump/ExpressionSaturateWriter.lean) | `directory_length` gives the sum of the local row counts. `writer_iff` uses output depth in the reverse direction. `of_full` and `strict` compare with tranche 74 on chains. `by_palette` transfers the sufficient condition $W\le g(k)(n+1)^e$ to synthesis. |
| [ExpressionSaturateAllowance](../MathProofs/HasseJump/ExpressionSaturateAllowance.lean) [ExpressionSaturateQueries](../MathProofs/HasseJump/ExpressionSaturateQueries.lean) | `global_bulk` bounds $(k+1)^{k-1}$ by $W+6^4 2^{25}+16$. `compiler_bound` absorbs the allowance at $4k+j$ for $j\le2$. `report_spec`, `same_list`, `report_time` and `indexing_time` include orientation and the unweighted slot queries after expansion. |
| [ExpressionSaturateGuard](../MathProofs/HasseJump/ExpressionSaturateGuard.lean) | `ready_eq` eliminates the redundant spread check from the certificate condition. `same_residual` and `bounds` compare both modes with $W_U\le W_D\le W_U^3$. |
| [ExpressionSaturatePentagon](../MathProofs/HasseJump/ExpressionSaturatePentagon.lean) [ExpressionSaturateCycle](../MathProofs/HasseJump/ExpressionSaturateCycle.lean) [ExpressionSaturateObstruction](../MathProofs/HasseJump/ExpressionSaturateObstruction.lean) | In `Saturated.Pentagon`, `tail t` removes just $(1,2),(1,3)$ from a chain of $t+5$ vertices. `bounded`, `size`, `whole` and `unresolved` give a single unresolved component with that many profiles and palette at most five. `long` gives at least $4^{t+5}$ rows. `obstruction` and `no_writer` exclude FPT emission of this directory on the tree machine. |
| [ExpressionSaturateBase](../MathProofs/HasseJump/ExpressionSaturateBase.lean) [ExpressionSaturateTail](../MathProofs/HasseJump/ExpressionSaturateTail.lean) | `Pentagon.start` gives the 15-instruction base. `Segment.step` preserves the unique exposed endpoint. `short` uses $15+5t$ instructions on $t+5$ vertices, and `three` pins both minimum palettes to three. |

The general fixed-parameter question for returning one minimum-palette tape is open. The directory obstruction uses the five-colour sweep estimate alone, independently of the sharper three-colour construction. Earlier signed and sparse packet questions remain separate.

### G2. Joint audit routing

The [joint helper](../../research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) checks the order of all 27 proof files against [JumpStarAudit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean). Its default path reads only source. For the coordinator run it creates one fresh package root with current HasseJump and HasseTreedepth and the pinned HasseStarForest. It compares the sweep inventory and explicit axiom reports before the kernel replay. The actual joint verification is pending.

## Tranche 79 drafts

**PARTIAL and UNVERIFIED.** See the [preprint](../../preprints/hasse-jump-treewidth/README.md#tranche-79-draft), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-79-replays) and [verification record](../../VERIFY-196.md#tranche-79). Use `HasseJump.Clique.Search.Exterior` unless otherwise indicated. The Boolean `true` requests directed links and `false` requests symmetric links.

### G4. Exact synthesis with arbitrary listed supports

For a trial palette $a$, let $V(a)=(a+1)^a2^{a^2}$ and $H=n^2+3n+1$. Each subterm support must occur as an increasing list of names in $D$. Both children may use the same colour. A key holds an actual support, one permitted exterior row per colour or zero, and a future bit per ordered colour pair. A positive digit permits the colour to go unused.

| Sources | Proof obligation |
|---|---|
| [ExpressionExteriorTrack](../MathProofs/HasseJump/ExpressionExteriorTrack.lean) [ExpressionExteriorFork](../MathProofs/HasseJump/ExpressionExteriorFork.lean) | `Tracks` gives each replacement vertex an original witness of the same colour and exterior row. `replace_pair` moves the two endpoints successively, keeping the children's common future. |
| [ExpressionExteriorGuide](../MathProofs/HasseJump/ExpressionExteriorGuide.lean) [ExpressionExteriorLength](../MathProofs/HasseJump/ExpressionExteriorLength.lean) | `Guided.number` preserves the support tests under renaming. `Pruned.paint` handles vacant targets. `compress` prunes inside the tree, preserving the root colours, edges and support with no increase in length and at most $H$ nodes. |
| [ExpressionCutRows](../MathProofs/HasseJump/ExpressionCutRows.lean) [ExpressionExteriorIds](../MathProofs/HasseJump/ExpressionExteriorIds.lean) | The numerical row code and its cost are exposed. `index_eq` identifies equal paired rows after deduplication. `pts_index` charges the scan for the first matching index in that deduplicated list. |
| [ExpressionExteriorJudge](../MathProofs/HasseJump/ExpressionExteriorJudge.lean) [ExpressionExteriorKey](../MathProofs/HasseJump/ExpressionExteriorKey.lean) | `accepts_iff` decodes the length, support, address and future tests. `address` takes a representative of each occupied colour in the original term and characterizes exactly its admissible replacements on that support. |
| [ExpressionExteriorTable](../MathProofs/HasseJump/ExpressionExteriorTable.lean) [ExpressionExteriorExact](../MathProofs/HasseJump/ExpressionExteriorExact.lean) | `entry` checks every stored term. `store` retains a shortest passing candidate and `simulate` follows the reference term in context. `attain` compares lengths after guide-preserving pruning. `exact_iff` decides existence at a fixed palette. |
| [ExpressionExteriorRun](../MathProofs/HasseJump/ExpressionExteriorRun.lean) [ExpressionExteriorCost](../MathProofs/HasseJump/ExpressionExteriorCost.lean) [ExpressionExteriorTrial](../MathProofs/HasseJump/ExpressionExteriorTrial.lean) | `run_eq` commutes the rounds with numerical coding including tie order. `shortest` recovers a tape. `pts_advance`, `run_size` and `trial_time` charge the rounds with at most the list length times $V(a)$ entries. |
| [ExpressionCutBuild](../MathProofs/HasseJump/ExpressionCutBuild.lean) [ExpressionExteriorLayout](../MathProofs/HasseJump/ExpressionExteriorLayout.lean) [ExpressionExteriorCap](../MathProofs/HasseJump/ExpressionExteriorCap.lean) | `Cuts.Drawing.join_shape` exposes the fork, links and paints. `layout_of_context` gives a listed tree of maximum sibling charge at most $\min(2a,n)$. `Layout.draw` gives the reverse construction with a positive palette covering the charge. `AdmitsOn.top` justifies the last trial at $n+1$. |
| [ExpressionExteriorMinimum](../MathProofs/HasseJump/ExpressionExteriorMinimum.lean) [ExpressionExteriorTime](../MathProofs/HasseJump/ExpressionExteriorTime.lean) | `spec` minimizes first the palette and then the guided length. `failure_iff` distinguishes a missing witness from an empty presentation. `time` and `fpt` include the scan and output, with the last trial as parameter on failure. |
| [ExpressionExteriorAll](../MathProofs/HasseJump/ExpressionExteriorAll.lean) | `allSets` generates $2^n$ entries using only one nonzero digit. `listed_all` covers every support. `discover_spec` and `discover_time` give a globally shortest minimum-palette presentation in time and written size polynomial in $2^n+V(k)+n$. |

### G4. A polynomial test and discovery on a family

`Fast` charges both time and written size by $f(k)(n+1)^c$ on the specified family, with unrestricted minimum $k$. Algorithms need no evaluation procedure for the bounding function. The polynomial test returns zero on failure. On success its value is between the restricted minimum and twice that minimum.

| Sources | Proof obligation |
|---|---|
| [ExpressionCutCost](../MathProofs/HasseJump/ExpressionCutCost.lean) [ExpressionCutTime](../MathProofs/HasseJump/ExpressionCutTime.lean) [ExpressionExteriorScreen](../MathProofs/HasseJump/ExpressionExteriorScreen.lean) | Reuse the numerical update with the supplied guide and the node budget $n$. `Screen.sound` and `Screen.stored` handle canonical children even when a splitter is malformed. `Screen.test_iff` decides existence of a layout for a given sibling budget. |
| [ExpressionExteriorEstimate](../MathProofs/HasseJump/ExpressionExteriorEstimate.lean) [ExpressionExteriorScreenTime](../MathProofs/HasseJump/ExpressionExteriorScreenTime.lean) | `Screen.viable_iff`, `Screen.zero_iff` and `Screen.bounds` connect the estimate to exact synthesis. `Screen.pts_estimate` uses the filter size bound and the least successful budget scan. `Screen.criterion` and `Screen.order_criterion` characterize bounded discovery by a positive, parameter-bounded numerical result on guides or permutations. |
| [ExpressionExteriorGuard](../MathProofs/HasseJump/ExpressionExteriorGuard.lean) | `Screen.recover` restores the original failure code after sending a fixed empty input to the expensive phase. `Screen.guarded` charges zero as the palette parameter on failure and the actual guided minimum on success. `Screen.by_estimate` uses the polynomially computable parameter. |
| [ExpressionClean](../MathProofs/HasseJump/ExpressionClean.lean) [ExpressionExteriorIntervals](../MathProofs/HasseJump/ExpressionExteriorIntervals.lean) [ExpressionExteriorOrder](../MathProofs/HasseJump/ExpressionExteriorOrder.lean) | `Coded.unique_iff` and `Coded.origin` identify the leaf set and its lack of repeats. `interval_count` gives $(n+1)^2$ slots in the support list for a permutation. `permutation_iff` forgets the bracketing and the colours. |
| [ExpressionExteriorFPT](../MathProofs/HasseJump/ExpressionExteriorFPT.lean) [ExpressionExteriorEquivalence](../MathProofs/HasseJump/ExpressionExteriorEquivalence.lean) | `Fast.synthesize` charges search to generation. `orders_iff` and `guides_iff` preserve the same palette bound as tape generation. `exact_discovery` specializes to the identity. `approximate_discovery` allows a change of bound and uses listed layouts. |
| [ExpressionExteriorReports](../MathProofs/HasseJump/ExpressionExteriorReports.lean) | `Fast.compile` charges a compiler allowance at the actual returned palette. `Tapes.reports`, `Layouts.reports` and `Orders.reports` give the unweighted feasible-set histogram, jump number and one minimizing extension in the undirected mode. |
| [ExpressionSaturateBase](../MathProofs/HasseJump/ExpressionSaturateBase.lean) [ExpressionSaturateTail](../MathProofs/HasseJump/ExpressionSaturateTail.lean) [ExpressionExteriorTails](../MathProofs/HasseJump/ExpressionExteriorTails.lean) | `Saturated.Pentagon.start_order` and `Segment.step_order` expose the leaf order. `tails` and `separation` show that input intervals suffice on the family forcing exponential explicit directories in tranche 78. |
| [ExpressionExteriorContact](../MathProofs/HasseJump/ExpressionExteriorContact.lean) [ExpressionExteriorSpan](../MathProofs/HasseJump/ExpressionExteriorSpan.lean) | `first_contact` finds a listed support with an edge and at most $a$ vertices when both full neighbourhoods jointly distinguish vertices. `short_edge` bounds the shortest edge distance in the given numbering by $a-1$. |
| [ExpressionExteriorMatching](../MathProofs/HasseJump/ExpressionExteriorMatching.lean) [ExpressionExteriorPairs](../MathProofs/HasseJump/ExpressionExteriorPairs.lean) [ExpressionExteriorSharp](../MathProofs/HasseJump/ExpressionExteriorSharp.lean) | `Matching.two` and `Matching.sharp` give palettes two and $m+1$ respectively for unrestricted and input-interval presentations of the $m$ disjoint pairs. `Matching.no_bound` rules out every bound depending only on the unrestricted minimum for this fixed guide. |

The [umbrella](../MathProofs/HasseJump.lean) imports all 32 new modules. `ExteriorAudit` in the [full audit](../HasseJumpAudit.lean) requests 195 declaration checks and axiom reports, ten examples and two numerical blocks. All remain to be run. General fixed-parameter discovery still requires generating a suitable permutation or guide. The earlier sparse and signed packet generation questions remain open.

## Tranche 80 drafts

**G4 · PARTIAL and UNVERIFIED.** See the [paper](../../preprints/hasse-jump-treewidth/README.md#tranche-80-draft), [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-80-replays) and [build handoff](../../VERIFY-196.md#tranche-80-checks). Names below are relative to `HasseJump.Clique.Search.Probe`. The entry point is `Numeric.decision`. It assumes a polynomial test for the existence of a side at a prescribed terminal split and rank budget, equivalently a polynomial routine returning the minimum binary cut rank. It yields bounded-palette tapes in both readings and unweighted reports on every order. The scalar routine still needs implementation and a cost proof in the Lean model.

### G4. A common permutation

Write $k$ for the unrestricted minimum undirected palette and $L=2^{3k+1}$. A pending region $S$ carries a disjoint set $T$ of exterior vertices. Agreement on $T$ determines the outside row of any vertex in $S$. The procedure sees neither the palette nor a partition tree.

| Sources | Proof obligation |
|---|---|
| [ExpressionProbe](../MathProofs/HasseJump/ExpressionProbe.lean) [ExpressionProbeWitness](../MathProofs/HasseJump/ExpressionProbeWitness.lean) | `Tests.restrict` keeps the old tests inside the chosen side and adds tests for that side. `Tests.peel` adds the removed name. `Tests.binary` bounds the symmetric load by $2^{\lvert T\rvert}$. `witnesses` obtains small tests in both directions from a single row count. |
| [ExpressionProbeBalance](../MathProofs/HasseJump/ExpressionProbeBalance.lean) [ExpressionProbeTerminal](../MathProofs/HasseJump/ExpressionProbeTerminal.lean) [ExpressionProbeQuery](../MathProofs/HasseJump/ExpressionProbeQuery.lean) | `balance` finds a node of an unknown presentation containing between a third and two thirds of the terminals. `Separates` compares answer prices with all competing loads. `exists_oracle` is an exhaustive existence proof. `query_spec` bounds the first cheapest balanced answer among `queries` by $k$. |
| [ExpressionProbeSplit](../MathProofs/HasseJump/ExpressionProbeSplit.lean) [ExpressionProbeWalk](../MathProofs/HasseJump/ExpressionProbeWalk.lean) | `cut_spec` refreshes tests even when the global cut misses the region. Peeling immediately uses the last unit of slack in $3k+1$. `divide_spec` always produces two nonempty smaller children at a fork. `walk_spec` accounts for every trial and proves the interval layout with arbitrary surrounding lists. |
| [ExpressionProbeOrientation](../MathProofs/HasseJump/ExpressionProbeOrientation.lean) [ExpressionProbeOrder](../MathProofs/HasseJump/ExpressionProbeOrder.lean) | `directed_load` adds the outgoing-cover bit to each undirected row. `orient` reuses the partition. `count` bounds structural queries by $\max(0,n-1)L$. `perm`, `supports` and `admits` give the same permutation at budgets $2L$ and $4L$. `budget_le` changes to the respective width parameter. |

### G4. Minimum terminal cuts

For prescribed $W\subseteq T$ the allowed sides lie between $W$ and $U=V\setminus(T\setminus W)$. Each owner supplies its unit vector and adjacency row. A lower witness consists of independent tags in $U$, at most one per free owner, numbering at least $\lvert U\rvert+\rho(S)$ for the claimed side $S$.

| Sources | Proof obligation |
|---|---|
| [ExpressionProbeRank](../MathProofs/HasseJump/ExpressionProbeRank.lean) [ExpressionProbeRankTests](../MathProofs/HasseJump/ExpressionProbeRankTests.lean) | `rank_le_load` and `rank_complement` compare binary rank with row counts and reverse a symmetric cut. `column_agreement` and `spanning_tests` propagate equality by linearity. `rank_oracle` turns a minimizing side into qualifying answers. |
| [ExpressionProbeRankCertificate](../MathProofs/HasseJump/ExpressionProbeRankCertificate.lean) [ExpressionProbeRankPool](../MathProofs/HasseJump/ExpressionProbeRankPool.lean) | `independent_bound` counts inside coordinates and exterior rank. `RankCertificate.minimum` charges each tag outside a competing side to a different free owner. `pool_full` gives the exact dimension $\lvert A\rvert+\rho(A)$ by projection. |
| [ExpressionProbeRankSubmodular](../MathProofs/HasseJump/ExpressionProbeRankSubmodular.lean) [ExpressionProbeThinning](../MathProofs/HasseJump/ExpressionProbeThinning.lean) [ExpressionProbeDuality](../MathProofs/HasseJump/ExpressionProbeDuality.lean) | `pool_submodular` applies dimension submodularity to tagged pools. `Enough.erase_pair` uncrosses two putative deletion failures. `Enough.thin` and `certificate_iff` give an independent certificate for every minimizing side. The pool inequalities quantify over all competitors. |
| [ExpressionProbeSpan](../MathProofs/HasseJump/ExpressionProbeSpan.lean) [ExpressionProbeExchange](../MathProofs/HasseJump/ExpressionProbeExchange.lean) [ExpressionProbeMatch](../MathProofs/HasseJump/ExpressionProbeMatch.lean) | `FreeFamily.restrict` removes several tags using the individual deletion tests and independence. `layer` grows the set of missing owners along arcs defined by loss of span. `Matching.replace` preserves size and the fixed span. `Matching.add` gains one tag. |
| [ExpressionProbeSeed](../MathProofs/HasseJump/ExpressionProbeSeed.lean) [ExpressionProbeBack](../MathProofs/HasseJump/ExpressionProbeBack.lean) | `initial_valid` starts from a greedy basis. `Moved.puncture` preserves the deletion inclusion at each still unreached representative. `back_spec` follows first arrivals backwards and carries out the exchanges in forward order. `augment` inserts the final outside vector. |
| [ExpressionProbeClosed](../MathProofs/HasseJump/ExpressionProbeClosed.lean) [ExpressionProbeTight](../MathProofs/HasseJump/ExpressionProbeTight.lean) [ExpressionProbeLeast](../MathProofs/HasseJump/ExpressionProbeLeast.lean) | `Matching.closed` exhibits a certified cut on exhaustion. Equality in the tag bounds forces every source into every minimizing side by `Matching.tight`. `Matching.contained` keeps the layers there and `Matching.least` gives the least side by inclusion. |
| [ExpressionProbeSearch](../MathProofs/HasseJump/ExpressionProbeSearch.lean) | `seek_spec` and `rounds_spec` allow $n+1$ layers in each of $n+1$ rounds, using strict growth and the ambient dimension. `solve_least` and `solve_spec` specify the result. `solve_oracle` supplies the structural interface. These definitions use mathematical span predicates and finite choices. |

### G4. Numerical program and cost hypothesis

The numerical inputs use the order and ordinary lists of names. Correctness of the service is needed only for canonical inputs. Polynomial time and written size are required on all inputs. The logical witness of independence need never be emitted.

| Sources | Proof obligation |
|---|---|
| [ExpressionProbeBatch](../MathProofs/HasseJump/ExpressionProbeBatch.lean) [ExpressionProbeBatchTime](../MathProofs/HasseJump/ExpressionProbeBatchTime.lean) | `Numeric.chooseCut_eq` implements the entire batch using list doubling, canonical projection, filtering and left-biased minimization. `Numeric.chooseCut_time` charges a polynomial in $2^{\lvert T\rvert}$ plus input size, conditional on the service cost. |
| [ExpressionProbeStack](../MathProofs/HasseJump/ExpressionProbeStack.lean) [ExpressionProbeRun](../MathProofs/HasseJump/ExpressionProbeRun.lean) | `Numeric.children_eq` implements the two kinds of forks. `Numeric.execute` takes $\max(1,2s-1)$ transitions on a job of size $s$ with arbitrary tail and output prefix. `Numeric.final_eq` includes padding to $2n+1$ transitions. |
| [ExpressionProbeStackTime](../MathProofs/HasseJump/ExpressionProbeStackTime.lean) [ExpressionProbeSpace](../MathProofs/HasseJump/ExpressionProbeSpace.lean) [ExpressionProbeIterate](../MathProofs/HasseJump/ExpressionProbeIterate.lean) | `Numeric.tick_time` charges a batch even on a leaf or an idle step. `Numeric.Ready.step` bounds growth by $4(n+1)^2+6$. `Numeric.bill_le` bounds each visited input. `iterate_fast` charges the actual fold prefixes without supplying a bound to the machine. |
| [ExpressionProbeDiscovery](../MathProofs/HasseJump/ExpressionProbeDiscovery.lean) [ExpressionProbeService](../MathProofs/HasseJump/ExpressionProbeService.lean) | `Numeric.fast_order` and `Numeric.discovery` invoke the tranche 79 guide construction. `Numeric.selected` uses the bounded search. `Numeric.reduction` deduces tapes, feasible-set counts by size, jump number and one minimizing list from `Numeric.Returns` and `PTS`. |
| [ExpressionProbeValueTime](../MathProofs/HasseJump/ExpressionProbeValueTime.lean) [ExpressionProbeValue](../MathProofs/HasseJump/ExpressionProbeValue.lean) | `forced` characterizes membership by an increase in optimum after one extra exclusion. `Numeric.reconstruct_eq` recovers the canonical side. `Numeric.via_values` separates optimization from extraction of tests on one ordinary cut. |
| [ExpressionProbeColumns](../MathProofs/HasseJump/ExpressionProbeColumns.lean) [ExpressionProbePivots](../MathProofs/HasseJump/ExpressionProbePivots.lean) | `masked_rank` identifies a prefix of columns. `pivots_spec` retains each strict dimension increase. These indices span, and their distinct previous dimensions bound their number by the rank. |
| [ExpressionProbeMask](../MathProofs/HasseJump/ExpressionProbeMask.lean) [ExpressionProbeExtract](../MathProofs/HasseJump/ExpressionProbeExtract.lean) [ExpressionProbeScalar](../MathProofs/HasseJump/ExpressionProbeScalar.lean) | `Numeric.masked_height` and `Numeric.masked_edge` encode the prefix on the original names by an order of height at most two. `Numeric.prefixRank_eq` prescribes every vertex. `Numeric.extracts` and `Numeric.pts_bases` supply both test sets using only the scalar routine. `Numeric.scalar` needs `Numeric.Values` and `PTS`. |
| [ExpressionProbeDecision](../MathProofs/HasseJump/ExpressionProbeDecision.lean) | `Numeric.Decides` asks for a Boolean on a rank budget. `Numeric.rejections_spec` counts failed tests below $n$ including the empty scan. `Numeric.decision_iff` and `Numeric.decision` reduce the machine hypothesis to `PT` for this predicate. |

The [umbrella](../MathProofs/HasseJump.lean) imports all 42 new library modules. `ProbeAudit` in the [full audit](../HasseJumpAudit.lean) queues 234 declaration and axiom checks, nine examples and four numerical blocks. All await execution. The written search and [binary implementation](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_terminal_cut_replay.py) do not discharge the scalar hypothesis in Lean. General fixed-parameter discovery at the unrestricted minimum and generation of the earlier signed and sparse packets in polynomial time at fixed palette remain open here.

## Tranche 81 drafts

**PARTIAL and UNVERIFIED.** The build of `0606bd543931` on bakkie returned 1 with 38 errors. The fetched successor `e7788c512377` had the same Lean sources. No fresh Lean result is available. The [handoff](../../VERIFY-196.md#tranche-81-checks) lists the required runs. See also the [four finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-81-replays).

### Reported failures

| Area | Source changes by inspection |
|---|---|
| [AnnotationBase](../MathProofs/HasseJump/AnnotationBase.lean), [AnnotationNames](../MathProofs/HasseJump/AnnotationNames.lean), [AnnotationRewire](../MathProofs/HasseJump/AnnotationRewire.lean) | Use the disjoint sum constructors, give the empty-domain injection explicitly and split product membership only after the pair is exposed. |
| [CliqueClauses](../MathProofs/HasseJump/CliqueClauses.lean), [ClauseReduction](../MathProofs/HasseJump/ClauseReduction.lean) | Extract the two range bounds and Boolean tests separately, index the adjacency lemma explicitly and expose the source and target of the noncomputable parsimonious map. |
| [CountSchedule](../MathProofs/HasseJump/CountSchedule.lean), [SlotBinary](../MathProofs/HasseJump/SlotBinary.lean) | Rewrite each recursive child once. Charge the final vertex scan with a generic cursor cost before instantiating the slot program. |
| [AnchorQuery](../MathProofs/HasseJump/AnchorQuery.lean), [ThinInput](../MathProofs/HasseJump/ThinInput.lean) | Transport the three width inequalities through the anchor cardinality. Split the four endpoint cases and cancel the common core offset explicitly. |
| [OrientFrames](../MathProofs/HasseJump/OrientFrames.lean) and related declarations | Bring the parameterized order definitions into scope and use the Boolean equivalences for direct implication projections. |

### One exact report

The common lemma [WidthContraction](../MathProofs/HasseJump/WidthContraction.lean) gives `Frontier.contract_width` for a surjection with connected fibres and a representative edge for each output edge. A missing occurrence between a fibre member and the highest home would force every member below the missing bag. `contract_stars` discharges connectivity when the fibre contains a common neighbour. The next modules live under `HasseJump.Frontier.Exact`.

| Modules | Statements |
|---|---|
| [BagCompletion](../MathProofs/HasseJump/BagCompletion.lean), [BagCompletionTrial](../MathProofs/HasseJump/BagCompletionTrial.lean) | `Completion.fill_spec` preserves the input edges and seals all co-occurrences. `trial` places one endpoint above all vertices. `limited` needs correct decisions only through actual width $k+1$ for a scan at $k$. |
| [BagCompletionClique](../MathProofs/HasseJump/BagCompletionClique.lean), [BagCompletionStep](../MathProofs/HasseJump/BagCompletionStep.lean) | `entrance` extends a clique of contacts by one member of the connected region. `component`, `available` and `step` preserve the border using the original Hasse edges. |
| [BagCompletionTape](../MathProofs/HasseJump/BagCompletionTape.lean), [BagCompletionReport](../MathProofs/HasseJump/BagCompletionReport.lean) | `tree_spec` and `extract` produce one fork per interior vertex. `output_at` suffices once the correct budget is located. `output_spec` uses arbitrary graph decisions through the true width. |
| [BagIncidence](../MathProofs/HasseJump/BagIncidence.lean), [BagIncidenceCode](../MathProofs/HasseJump/BagIncidenceCode.lean) | `Incidence.query_iff` transports the test to $n+n^2$ numbered elements at height at most two for $k\ge2$. Attach a leaf bag in one direction and contract the fibres in the other. |
| [BagIncidenceReport](../MathProofs/HasseJump/BagIncidenceReport.lean), [BagIncidenceExample](../MathProofs/HasseJump/BagIncidenceExample.lean) | `Incidence.solve_spec` combines the fixed cutoff one with Boolean answers at budgets $2$ through $w$ on orders of width at most $w+1$. Both verdict bits pass, both scalar minima are attained and the tape has $2n+1$ records. `example_report` instantiates the test using the earlier exact search. |
| [BagCompletionTrace](../MathProofs/HasseJump/BagCompletionTrace.lean), [BagIncidenceTrace](../MathProofs/HasseJump/BagIncidenceTrace.lean), [BagIncidenceCalls](../MathProofs/HasseJump/BagIncidenceCalls.lean) | `same_report` transfers the questions and the entire report under agreement on the observed transcript. `calls` bounds each actual query and gives the exact length in terms of the missing pair list. `local_spec` compares only those replies to the existing exact test. |

The paper counts $w-1+\binom n2-|E|$ external calls for $w\ge2$ and none for smaller widths. The cost of finding one exact witness in the proposed width bound remains open. The new Lean draft uses mathematical choices and does not charge the wrapper.

### Private pairs at height at most two

These modules use `HasseJump.PairProjection`. Only the final complexity implication below needs the joint development.

| Modules | Statements |
|---|---|
| [PairProjectionCount](../MathProofs/HasseJump/PairProjectionCount.lean), [PairProjection](../MathProofs/HasseJump/PairProjection.lean) | `lift_count` and `consecutive` allow any generating relation with strict closure. `ranked` uses the lower positions of a single optimal list. `pts_code` computes the order on the owners. |
| [PairProjectionOrder](../MathProofs/HasseJump/PairProjectionOrder.lean), [PairProjectionTest](../MathProofs/HasseJump/PairProjectionTest.lean) | `recognize`, `test_iff` and `pts_test` test the promise by checking parity, private edges and the diagonal of strict reachability. `project` identifies the count and the truncated jump number. The list transport uses [next_map in CodedPairs](../MathProofs/HasseJump/CodedPairs.lean). |
| [PairProjectionPath](../MathProofs/HasseJump/PairProjectionPath.lean), [PairProjectionStars](../MathProofs/HasseJump/PairProjectionStars.lean), [PairProjectionGeometry](../MathProofs/HasseJump/PairProjectionGeometry.lean) | `potential` integrates edge increments using leaves. `no_five` excludes a directed two-edge path and an alternating three-edge path on the owners via their lifted paths. `uniform_stars` and `project_stars` choose a consistent direction at each centre. |
| [PairProjectionList](../MathProofs/HasseJump/PairProjectionList.lean), [PairProjectionWidth](../MathProofs/HasseJump/PairProjectionWidth.lean) | `owners_valid` removes duplicate owners. `deletion` allows a single deleted copy. Independently, `width` transfers Hasse treewidth and feedback number upper bounds without any supplied list. |
| [PairProjectionReduction](../MathProofs/HasseJump/PairProjectionReduction.lean), [JumpStarCounting](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) | `down` and `up` are parsimonious reductions. `equivalent` transfers FPT counting in both directions. The joint draft `JumpStar.Matrix.sharp_of_uniform` composes with the conditional consequence for the diameter-four target. |

The [umbrella](../MathProofs/HasseJump.lean) imports all 24 new modules. The [full audit](../HasseJumpAudit.lean) and the corresponding [focused](../HasseJumpSolutionAudit.lean) or [joint](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) audit queue type and axiom queries for 127 new named definitions, abbreviations and theorems. The joint and full roots also exercise a three-owner chain, a cycle, odd and empty orders, and repeated owners. These commands await execution.

## Tranche 82 drafts

**PARTIAL and UNVERIFIED.** The [TeX](../../preprints/hasse-jump-treewidth/paper.tex) adds `sec:probe-machine`, `sec:probe-guides` and `sec:uniform-mail`. The [verification record](../../VERIFY-196.md#tranche-82-checks) distinguishes the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-82-replays) from the pending Lean runs.

### Terminal rank and bounded palettes

The new modules use `HasseJump.Clique.Search.Probe.Elim` and `HasseJump.Clique.Search.Probe.Table`. The scalar machine takes the poset and the canonical lists for the terminal set and its required subset. Its running-time and output-size predicates cover all lists.

| Modules | Statements |
|---|---|
| [ExpressionProbeElim](../MathProofs/HasseJump/ExpressionProbeElim.lean), [ExpressionProbeElimScan](../MathProofs/HasseJump/ExpressionProbeElimScan.lean), [ExpressionProbeElimTime](../MathProofs/HasseJump/ExpressionProbeElimTime.lean) | `step_iff` transports span membership through a pivot step. `scan_spec` clears all scanned coordinates. `contains_iff` and `pts_contains` give a binary membership test with zero padding, truncation and a cost bound on the fold. |
| [ExpressionProbeTable](../MathProofs/HasseJump/ExpressionProbeTable.lean), [ExpressionProbeNames](../MathProofs/HasseJump/ExpressionProbeNames.lean), [ExpressionProbeTableRows](../MathProofs/HasseJump/ExpressionProbeTableRows.lean) | `Lists` identifies duplicate-free names with a family of tags. `clip` filters the fixed directory. `row_eq`, `check_spec` and `pts_check` connect unit and cover rows to the numerical test. |
| [ExpressionProbeTableSeed](../MathProofs/HasseJump/ExpressionProbeTableSeed.lean), [ExpressionProbeOptions](../MathProofs/HasseJump/ExpressionProbeOptions.lean), [ExpressionProbeTickets](../MathProofs/HasseJump/ExpressionProbeTickets.lean) | `seed_spec` starts with a basis on required vertices. `LayerTable` stores a witness with its owner vacant. `choose_spec` and `grow_spec` use [advance_path](../MathProofs/HasseJump/ExpressionProbeBack.lean) for first arrivals and retain earlier witnesses. |
| [ExpressionProbeTableSearch](../MathProofs/HasseJump/ExpressionProbeTableSearch.lean), [ExpressionProbeCapacity](../MathProofs/HasseJump/ExpressionProbeCapacity.lean), [ExpressionProbeTableResult](../MathProofs/HasseJump/ExpressionProbeTableResult.lean) | `search_layer` and `stable` give either an exit or a closed layer. `matching_le` bounds the family by the number of allowed vertices plus the minimum rank. `improve_spec` gives equality or a gain. `finish_length` and `values` read the value after exactly $n$ rounds. |
| [ExpressionProbeTableBankTime](../MathProofs/HasseJump/ExpressionProbeTableBankTime.lean), [ExpressionProbeTableStepTime](../MathProofs/HasseJump/ExpressionProbeTableStepTime.lean), [ExpressionProbeTableTime](../MathProofs/HasseJump/ExpressionProbeTableTime.lean) | `pts_seed` charges initialization. `pts_tick` includes the scan over all candidates. `grow_size` controls every replacement independently of the predicate. `pts_search`, `pts_finish` and `pts_value` charge both iterations. |
| [ExpressionProbeMachine](../MathProofs/HasseJump/ExpressionProbeMachine.lean) | `minimum_spec`, `pts_minimum` and `threshold` supply both scalar interfaces. `service_spec` and `pts_service` recover the least side and both test lists. `common` and `discovery` supply the shared permutation, bounded palettes and unweighted reports without an oracle hypothesis. |

At undirected minimum $k$ one permutation supports at most $2L$ and $4L$ colours for $L=2^{3k+1}$. The machine counts feasible sets by size and returns the jump number and one optimal extension. Multiplicities of lists realizing a set are outside that report. Unrestricted minimum-palette discovery and polynomial generation of the earlier sparse and signed packets at each fixed palette remain open.

### The interval gap and a second guide

| Modules | Statements |
|---|---|
| [ExpressionProbeZero](../MathProofs/HasseJump/ExpressionProbeZero.lean), [ExpressionProbeGap](../MathProofs/HasseJump/ExpressionProbeGap.lean) | `rank_zero_iff` characterizes cuts without crossing edges. `Numeric.flat_reply` determines the triple if terminals dominate the graph and a rank-zero cut is feasible. On the two separated pairs `pairs_order` forces the input order for every certified service, and `gap` gives a three-colour interval minimum against an unrestricted two. |
| [ExpressionProbeGuides](../MathProofs/HasseJump/ExpressionProbeGuides.lean), [ExpressionProbeTwo](../MathProofs/HasseJump/ExpressionProbeTwo.lean) | `build_spec` minimizes palette and then length on the union of the discovered intervals and any extra supports. `build_time` only requires fast generation of that extra list. `improved` uses the leaf intervals of `Two.discover 4 0`. `improved_bounds` and `improved_exact` preserve the primary bound and give exactness through two, on a successful reserve test or at band at most one. `repaired` gives two colours on the separated pairs. |

### Untagged ordinary extension queries

| Modules | Statements |
|---|---|
| [PairProjectionMail](../MathProofs/HasseJump/PairProjectionMail.lean), [PairProjectionCost](../MathProofs/HasseJump/PairProjectionCost.lean) | `round_trip` and `mail` preserve each tag and binary word. `request_half` uses the paired anchor list. `star_cost` charges the local pairs and original reader. `star_parameters` halves the order size and bounds the new parameter. |
| [PairProjectionRows](../MathProofs/HasseJump/PairProjectionRows.lean), [PairProjectionPlain](../MathProofs/HasseJump/PairProjectionPlain.lean) | `questions` sends the compressed orders with their witnesses. `restore_eq` and `pts_restore` recover the tags by position. `plain_cost` charges both preparations and the restoration. The cost bound uses genuine words. |
| [JumpStarUniform](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarUniform.lean) | `Matrix.sharp_plain` exposes the nonadaptive reduction for every `SharpW1` source in the model. `Formula.ordinary_parameters` gives $r=k+1+(2k+1)^d$ questions with $r^2+1$ deletions each at weight $k$ and width $d$. |

The [umbrella](../MathProofs/HasseJump.lean) imports the 24 new library modules. The [full audit](../HasseJumpAudit.lean) queues 161 new public names and `advance_path`. The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) includes the four projection modules and the new joint proof. The [focused audit](../HasseJumpSolutionAudit.lean) is unchanged.

## Tranche 83 drafts

**PARTIAL and UNVERIFIED.** The [paper](../../preprints/hasse-jump-treewidth/README.md#tranche-83-draft) separates the machine assumptions, structural implications and written examples. See [finite evidence](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-83-replays) and the [build handoff](../../VERIFY-196.md#tranche-83-checks). All module links below are source pointers.

**Reported failures.** [SlotBinary](../MathProofs/HasseJump/SlotBinary.lean) now instantiates `Machine.service_time` for the digit service. The proof charges the final vertex scan separately from the cursor bound. The [full audit](../HasseJumpAudit.lean) queues this lemma and `CountProgram.Builder.assembleFor_spec`. The seven files from the failed snapshot still need a compiler run.

### Numbered height-two decisions

Use `HasseJump.Frontier.Exact.Incidence.Coded` and its `Writer` namespace. The decision input is a budget and a numbered short order. The machine time hypothesis includes rejected calls.

| Sources | Main statements |
|---|---|
| [Index](../MathProofs/HasseJump/BagIncidenceIndex.lean), [machine](../MathProofs/HasseJump/BagIncidenceMachine.lean), [value](../MathProofs/HasseJump/BagIncidenceValue.lean) | `lower_iff` transports the graph test at budgets at least two. `pts_lower` writes the matrix. `value_eq` and `value_time` charge the fixed-cutoff branch and a bounded scan which repeats the first successful external test. |
| [Fill](../MathProofs/HasseJump/BagIncidenceFill.lean), [step](../MathProofs/HasseJump/BagIncidenceFillStep.lean), [cost](../MathProofs/HasseJump/BagIncidenceFillTime.lean) | `simulate` tracks the current graph by saved insertions. `complete_spec` gives maximality, `saved_size` bounds prefixes under arbitrary replies and `result_time` charges the full scan. |
| [Rows](../MathProofs/HasseJump/BagIncidenceTapeRows.lean), [stack](../MathProofs/HasseJump/BagIncidenceTape.lean), [tick](../MathProofs/HasseJump/BagIncidenceTapeStep.lean), [space](../MathProofs/HasseJump/BagIncidenceTapeSpace.lean) | `region_eq`, `boundary_eq` and `pivots_eq` match the finite sets. `walk` leaves the pending jobs alone and prepends a complete subtree. `tick_size` and `stack_size` give the prefix bounds for `pts_writeTape`. |
| [Tape](../MathProofs/HasseJump/BagIncidenceTapeResult.lean), [joint output](../MathProofs/HasseJump/BagIncidenceTapeJoint.lean) | `recover_spec` gives a readable minimum-width tape with $2n+1$ records. `recover_time` is polynomial in $b(w)+n$. `joint_spec`, `joint_time` and `fpt_joint` add the earlier guess and optimal jump witness. The required decision allowance on all inputs remains open. |

### Counting without supplied deletions

| Sources | Main statements |
|---|---|
| [Obstructions](../MathProofs/HasseJump/PairProjectionObstructions.lean), [patterns](../MathProofs/HasseJump/PairProjectionPatterns.lean), [packing](../MathProofs/HasseJump/PairProjectionPack.lean) | `PairProjection.Intrinsic.fits_iff` and `hits_iff` use the original covers. `pack_hits` and `pack_bound` apply even when a row repeats an index. |
| [Ordinary orders](../MathProofs/HasseJump/PairProjectionIntrinsic.lean) | `selection_bounds` and `pts_selection` give a polynomial list within four times the minimum. `provide` and `forget` preserve ordinary counts. `counter_iff` relates FPT counters with and without the list. |
| [Paired orders](../MathProofs/HasseJump/PairProjectionHidden.lean) | `Hidden.halve_le` holds with arbitrary shortcuts. `double_bounds` gives both inequalities for the cover lift, allowing deletion of just one copy. `counter_iff` and `four_iff` retain the private-pair promise and require neither list nor jump number as input. |
| [Joint proof](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarIntrinsic.lean) | `Matrix.sharp_bare` sends ordinary posets. The reader's input words are unchanged by `bare_eq`. `sharp_of_intrinsic` and `sharp_of_hidden` transfer FPT counters to every `SharpW1` problem in the model. The proof depends on the pinned companion. |

### Exact local support search

In `HasseJump.Clique.Search.LocalSupports`, $s$ is the largest number of profiles for which neither local certificate succeeds. The two readings may have different values of $s$.

| Sources | Main statements |
|---|---|
| [Certificates](../MathProofs/HasseJump/ExpressionLocalCertificate.lean), [quotients](../MathProofs/HasseJump/ExpressionLocalQuotient.lean) | `quick_spec` certifies the local minimum including an interval trial at three. On a miss `shortest` uses every support of the quotient and expands clones. |
| [Assembly](../MathProofs/HasseJump/ExpressionLocalAssembly.lean), [cost](../MathProofs/HasseJump/ExpressionLocalTime.lean) | `spec` gives one tape at the unrestricted minimum $k$. `time` separates $2^s$ and $V(k)$. Global shortest length is not asserted. |
| [Cutoff](../MathProofs/HasseJump/ExpressionLocalGuard.lean), [machine](../MathProofs/HasseJump/ExpressionLocalAdaptive.lean) | `exact_of_gap`, `exact_sixteen` and `exact_twenty` handle strict gaps and the two absolute ranges. `adaptive_time` is FPT in $k$ on every order. `optimal_orders` with the explicit power bound returns an optimum-supporting permutation. |
| [List cost](../MathProofs/HasseJump/ExpressionLocalDirectory.lean), [separation](../MathProofs/HasseJump/ExpressionLocalSeparation.lean) | `writer_iff` characterizes the tree-machine cost of the actual concatenated subset lists. `of_saturated` transfers affordability from the earlier colouring lists. `tail_zero` and `strict` separate the two on a connected family of minimum palette three. |

The [umbrella](../MathProofs/HasseJump.lean) adds 25 modules. The [focused audit](../HasseJumpSolutionAudit.lean) adds all twelve width modules. The [joint audit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) adds the counting modules and the joint proof. The full audit queues every new public library name.

## Tranche 84

The [checks](../../VERIFY-196.md#tranche-84-checks) distinguish library compilation, the three declaration sweeps and the three fresh kernel replays. The status labels in earlier tranche entries record the evidence available at the time.

### Returning both optima

[JumpResult](../MathProofs/HasseJump/JumpResult.lean) gives the jump number and a realizing list from the order alone. [BagOutput](../MathProofs/HasseJump/BagOutput.lean) gives a decomposition with a bounded width. Attaining the **least** width is a separate task.

In [BagIncidenceTapeJoint](../MathProofs/HasseJump/BagIncidenceTapeJoint.lean), namespace `HasseJump.Frontier.Exact.Incidence.Coded.Writer`, the new `decision` problem uses the budget of the question as parameter. The size is the encoded size of the pair of budget and height-at-most-two order. From `FPT M decision`, `from_decision` obtains one FPT machine in the original Hasse treewidth that returns the minimum jump count, a realizing list and a minimum-width report with $2n+1$ tape records. Both verdict bits are true. The two inequalities against every passing solution provide the simultaneous minimality guarantee.

The time analysis replaces a possibly nonmonotone factor $f$ by its prefix sum through the budget. The machine does not compute this sum. The argument needs the decision bound on negative questions too. It supplies no such decision procedure.

### Removing advice from the counting batch

[PairProjectionHidden](../MathProofs/HasseJump/PairProjectionHidden.lean) proves `double_bounds` for the specific cover lift. Its least deletion to forests with each component of diameter at most four lies between the original distance to uniformly oriented stars and twice that distance. The seven-owner instance in the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-84-replays) attains the upper bound.

In [JumpStarIntrinsic](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarIntrinsic.lean), `JumpStar.Matrix.hidden_eq` proves equality of complete binary reply lists. `sharp_hidden` composes `sharp_bare` with the cover lift, with at most $b$ questions and minimum deletion at most $2(b^2+1)$ for the source parameter bound $b$. The counter receives only the numbered order under its height and private-pair promises. The proof charges the map, the written questions and replies, the original reader on genuine replies and the output word. The reduction assumes no efficient target counter. It uses the pinned companion through [JumpStarAudit](../../research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean).

### Controlling the returned palette

[ExpressionLocalAdaptive](../MathProofs/HasseJump/ExpressionLocalAdaptive.lean) in `HasseJump.Clique.Search.LocalSupports` extends [the guard](../MathProofs/HasseJump/ExpressionLocalGuard.lean). Write $k$ for the unrestricted minimum, $K$ for the guide palette and $s$ for the largest residual profile count. For any $j\ge k$, `cap` guarantees at most $j$ colours if the following implication holds.

$$
K>j \quad\Longrightarrow\quad 2^{\max(0,s-(j+1)^2)}\le(n+1)^e .
$$

For a fixed degree $e$ and $j=g(k)$, `capped_tapes` and `capped_orders` give FPT expression and supporting-permutation synthesis on any family satisfying this condition. The method tests neither family membership nor $g$. With $g(k)=k$ the residual assumption applies only to failures of the guide. With $g(k)=k+r$ it suffices to bound violations of the additive target. This leaves unrestricted FPT discovery of a minimum palette open.

## Tranche 85

The new declarations are in `HasseJump.Clique.Search.Cores`. Fix either reading of the Hasse diagram, a constant $e\ge 0$ and an order on $n$ vertices. Write $k$ for its minimum palette, $K$ for the palette returned by [`Probe.Table.improved`](../MathProofs/HasseJump/ExpressionProbeTwo.lean) and $B=2^{K^2}(n+1)^e$. The machine computes $B$ without knowing $k$.

### From approximate positions to exact tapes

For a reference permutation $X$, let $X_i$ be the set of its first $i$ names, stopping at the end. A leaf order is `Near` if each of its prefix sets $S$ satisfies $X_i\subseteq S\subseteq X_{i+h}$ for some $0\le i,h\le n$ with $2^h\le B$. Different prefixes may use different windows.

| Sources | Main statements |
|---|---|
| [Windows](../MathProofs/HasseJump/ExpressionCoreWindows.lean), [cost](../MathProofs/HasseJump/ExpressionCoreWindowTime.lean) | `framed_mem` covers each qualifying prefix. `window_mem` and `window_admits` recover subterm supports as differences of two prefixes. `pts_windows`, `allowance_time` and `patches_time` charge the list construction, including the power of two and repeated entries. |
| [Search](../MathProofs/HasseJump/ExpressionCoreDiscovery.lean), [displacement](../MathProofs/HasseJump/ExpressionCoreDisplacement.lean) | `search_spec`, `search_le` and `search_time` retain the earlier guarded palette as an upper bound and compete with every near presentation. By `near_of_shift`, maximum delay $a$ and advance $c$ suffice when $2^{\min(n,a+c)}\le B$. On any family, `near_iff` and `displacement_iff` separately characterize exact FPT discovery by generating a reference close to some optimum in the indicated sense. An exact tape gives zero displacement. |

### Restricting the remaining problem

A screen returns a bit and a tape. The tape must use the minimum palette whenever the bit is set. For any sound screen running in FPT time on every order, `reduction` equates unrestricted exact FPT discovery with exact FPT discovery on the orders satisfying `Reduced`. Their cover graphs are connected, their profile quotients preserve size and their screen bits are zero.

| Sources | Main statements |
|---|---|
| [Connectivity](../MathProofs/HasseJump/ExpressionCoreConnected.lean), [assembly](../MathProofs/HasseJump/ExpressionCoreAssembly.lean) | `connected` pulls a quotient component back to a closed set in the original component. `expand` restores the clones. By `assemble_spec`, local palettes may exceed their own minima if they all fit the global minimum. Their maximum with one is then exactly $k$. |
| [Cost](../MathProofs/HasseJump/ExpressionCoreTime.lean), [reduction](../MathProofs/HasseJump/ExpressionCoreReduction.lean) | `restore_fits` tests the component and its quotient. A hit sends the solver a fixed empty order and discards its answer. `call`, `restore_fast` and `assemble_fast` charge this constant even outside the promise, and bound local time and output factors by their prefix sums through $k$. `from_parts` completes the assembly in `reduction`. |
| [Screen](../MathProofs/HasseJump/ExpressionCoreScreen.lean), [remaining orders](../MathProofs/HasseJump/ExpressionCoreResidual.lean) | `remaining` and `unresolved` imply $k\ge3$, $K\ge4$, $(n+1)^e<2^{\max(0,n-K^2)}$, a failed forest test and no near three-colour presentation. `unrestricted_iff` asks for a generator meeting the displacement bound only on these reduced inputs. Its permutation may differ from the screen's reference. `natural_iff` uses the input numbering for that reference. |

### Exactness on families and a lower certificate

| Sources | Main statements |
|---|---|
| [Local search](../MathProofs/HasseJump/ExpressionCoreResidual.lean), [combined search](../MathProofs/HasseJump/ExpressionCoreCombined.lean) | `combined_time` charges synthesis using the primary guide and the leaf intervals of the global and assembled answers. `dominates` and `combined_exact` retain earlier exact cases and add a near optimum or `LocalFit`. By `local_sufficient`, whenever both screens miss, it suffices that the quotient's own guide fits $k$ or the quotient has a near presentation within $k$. The global minimum is used only in the analysis. |
| [Linear extension](../MathProofs/HasseJump/ExpressionCoreExtension.lean), [renamings](../MathProofs/HasseJump/ExpressionCoreTails.lean) | `forward_exact` uses a computed linear extension. If every pair more than $r$ places apart in some optimum leaf order is forward comparable, `forward_shift` bounds both displacements by $r$. It suffices that $2^{2r}\le 2^{k^2}(n+1)^e$. `mixed_exact` imposes this condition on the quotient of each component missing the quick test. `tails_exact` gives three colours for every renaming of the pentagon with an upper chain, even at $e=0$. `mixed_tails` permits arbitrary interleavings of components. |
| [Induced rows](../MathProofs/HasseJump/ExpressionCoreDistance.lean), [matching upper bound](../MathProofs/HasseJump/ExpressionCoreCombined.lean) | For a marked set $S$ of more than $j$ vertices, `Far` requires each pair of distinct undirected adjacency rows restricted to $S$ to differ in **more than $j$** positions. `support_bound` and `lower` give $k>j$ in either reading. By `far_of_codegree` minimum degree $a$ and maximum codegree $c$ within the marks suffice when $j+2c<2a$. `exact_of_core` certifies an earlier guarded answer using at most $j+1$ colours. `combined_of_distance` certifies the combined search given a near presentation on $j+1$ colours. Neither search needs the marked set as input. |

The distance argument uses two repeated colours at a fork. If each child contains at most $j$ marks, the marked colours within each child are distinct. More than $j$ marks at the fork force a same-colour pair across the children. Each vertex distinguishing their rows lies in the same child as its neighbour in the pair. There are more than $j$ such vertices, so they contain a second same-colour pair across the children. A vertex distinguishing both pairs would form a triangle with their two endpoints in its child. Thus the two difference sets are disjoint. Together they exceed the $2j$ marks available at the fork.

## Tranche 86

In `HasseJump.Clique.Search.Cores`, the namespace `Traces` uses the undirected cover cut rank even for directed presentations. The namespace `Prune` checks the incoming and outgoing rows for the chosen reading. All twenty files below have prefix `ExpressionCore`.

### Completing traces

- [Trace](../MathProofs/HasseJump/ExpressionCoreTrace.lean) and [TraceCount](../MathProofs/HasseJump/ExpressionCoreTraceCount.lean) use the minimum terminal rank test to extend a partial assignment one name at a time. `advance_exact` keeps the distinct projections of feasible sides. Their number never exceeds the final count. For positive cap $b$, `enumerate_iff` lists a side precisely when it is feasible and the count is at most $b$. [TraceTime](../MathProofs/HasseJump/ExpressionCoreTraceTime.lean) proves `pts_enumerate` with the cap charged, including cost on malformed lists.
- [RankList](../MathProofs/HasseJump/ExpressionCoreRankList.lean) doubles the cap on the empty assignment until a nonempty answer. This gives the complete list of $C_j$ sides of rank at most $j$. [RankCost](../MathProofs/HasseJump/ExpressionCoreRankCost.lean) charges the scans through the first success. [RankSearch](../MathProofs/HasseJump/ExpressionCoreRankSearch.lean) proves that every valid $j$-colour term is guided by this list. `discover_spec` minimizes node count among **all** presentations at minimum palette $k$.
- [RankTime](../MathProofs/HasseJump/ExpressionCoreRankTime.lean) proves `discover_time`, polynomial in $n+C_k+(k+1)^k2^{k^2}$. Neither unknown is supplied. `exact_of_few` needs $C_k$ bounded by a parameter function times a fixed power of $n+1$. On the tree machine `writer_iff` makes this condition necessary and sufficient for writing this particular directory.
- [RankBoundary](../MathProofs/HasseJump/ExpressionCoreRankBoundary.lean) confines both ends of every crossing edge to the two-step neighbourhoods of a column basis. [RankCount](../MathProofs/HasseJump/ExpressionCoreRankCount.lean) bounds $C_j$ on connected inputs by $(n+1)^j2^{jm+1}$ for neighbourhood size at most $m$. [RankDegree](../MathProofs/HasseJump/ExpressionCoreRankDegree.lean) uses $m=D(D+1)$ on component profile quotients. For fixed $j,D$, `pts_decideAt` and `decide_iff` give polynomial decisions including negative instances on this degree promise. `decide_degree` covers degree $D$ on the original graph too. The exponent may depend on $j$.

### Recognizing a polynomial case

- [PruneRows](../MathProofs/HasseJump/ExpressionCorePruneRows.lean) restricts the original cover graph to live names. [PrunePeel](../MathProofs/HasseJump/ExpressionCorePrunePeel.lean) proves that greedy success is equivalent to every nonempty induced subgraph admitting an isolate, a leaf or a pair of twins. The subtle case replaces a deleted vertex in a subset by its twin outside it. `failure` exhibits a stuck induced subgraph.
- [PruneTwin](../MathProofs/HasseJump/ExpressionCorePruneTwin.lean) duplicates a leaf, [PruneBuild](../MathProofs/HasseJump/ExpressionCorePruneBuild.lean) combines that step with forest insertion, and [PruneCost](../MathProofs/HasseJump/ExpressionCorePruneCost.lean) bounds the numerical implementation. [Prune](../MathProofs/HasseJump/ExpressionCorePrune.lean) gives a three-colour tape of at most $5n+1$ instructions and uses the earlier test through two to attain the minimum. `ferrers_minimum` covers both readings of every height-at-most-two order with nested predecessor sets.

### Reducing the remaining task

- [Hints](../MathProofs/HasseJump/ExpressionCoreHints.lean) tries each pair $(T,W)$ at every possible rank. It identifies a support $S$ if $W=T\cap S$ and at most $B=2^{K^2}(n+1)^e$ sides of rank at most $\rho(S)$ match this trace. The palette $K$ comes from the earlier combined guide. `trace_iff` is an equivalence for any promise.
- [TraceSearch](../MathProofs/HasseJump/ExpressionCoreTraceSearch.lean) retains the previous combined answer as a candidate. If the new palette is $r$, `inspect_sound` certifies optimality when $r\le3$ or $C_{r-1}\le B$. A nonempty capped list at $r-1$ detects the second condition. [TraceReduction](../MathProofs/HasseJump/ExpressionCoreTraceReduction.lean) combines the check with pruning and the earlier screen. `survivor` and `obstruction` give necessary conditions. `local_of_hints` suffices when only doubly missed quotient terms need help and can fit the global minimum.
- [ShortHints](../MathProofs/HasseJump/ExpressionCoreShortHints.lean) automatically tries all traces on up to a fixed $\ell$ names. `Hard` means every such trace of this support has more than $B$ completions at its own rank. `unrestricted` equates exact FPT discovery with generating hints for the hard supports of **one** optimum on the remaining inputs. `no_easy_three` excludes any three-colour term without a hard support there. `easy_exact` gives the positive family result. A generator on all survivors remains open.

See the [replay results](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-86-replays) and [verification record](../../VERIFY-196.md#tranche-86-checks).

## Tranche 87

The twenty modules below are in `HasseJump.Clique.Search.Cores.Traces.Grid`. Each filename starts with `ExpressionCoreGrid`. In either reading, $k$ denotes the minimum palette, $K$ the earlier guide palette, $C_j$ the number of sides of undirected cut rank at most $j$, and $B_a=2^{K^2}(n+1)^a$. A support is hard if every trace of it on at most $\ell$ names has more than $B_e$ completions at its own rank.

### The grid obstruction in every presentation

| Files | Result in Section 11.85 |
|---|---|
| [Base](../MathProofs/HasseJump/ExpressionCoreGridBase.lean), [OrderRows](../MathProofs/HasseJump/ExpressionCoreGridOrderRows.lean) | `Tail` attaches a path at the grid origin. `connected_of_tail` and `degree_of_tail` bound the cover graph. `distinct_profiles` separates grid cells and path vertices using their undirected neighbours. |
| [Order](../MathProofs/HasseJump/ExpressionCoreGridOrder.lean), [OrderExact](../MathProofs/HasseJump/ExpressionCoreGridOrderExact.lean) | `family` orients edges by parity and realizes the result as a numbered order. For $m\ge3$, `full_family` uses `attained` to prove exact height two and maximum degree four. |
| [Palette](../MathProofs/HasseJump/ExpressionCoreGridPalette.lean) | `width_of_positions` converts a span bound to an interval sweep. `linear_palette` reads the path backwards then the grid in row order. The palette is at most $\max(1,m)+2$ in both readings. |
| [Lines](../MathProofs/HasseJump/ExpressionCoreGridLines.lean), [Balance](../MathProofs/HasseJump/ExpressionCoreGridBalance.lean) | `rank_bound` selects nonconsecutive mixed rows or columns of an induced $6h$ square to give a binary identity submatrix. `balanced` descends the given term. `witness` finds a support of rank at least $h$ passing every guide accepted by that term. `lower` applies this to an optimum. |
| [Count](../MathProofs/HasseJump/ExpressionCoreGridCount.lean), [Growth](../MathProofs/HasseJump/ExpressionCoreGridGrowth.lean) | `completions` adds $s$ free names. `flip` lets us start with the smaller bit class. With $s=e+1$, `hard_of_rank` applies from rank $\lfloor\ell/2\rfloor+e+1$ once $\binom{n-\ell}{e+1}>B_e$. `choose_large` and `overflow` give an explicit sufficient size using the guide bound `cap`. |
| [Screen](../MathProofs/HasseJump/ExpressionCoreGridScreen.lean), [Obstruction](../MathProofs/HasseJump/ExpressionCoreGridObstruction.lean) | `survives_any` uses connectivity, distinct profiles, $k>3$ and $C_{k-1}>B_e$. `obstruction` fixes $h\ge\max(4,e+2,\lfloor\ell/2\rfloor+e+1)$ and $m=6h$. Every sufficiently long tail gives $h\le k\le m+2$, a hard support in **every** presentation and a failed certificate for every reference and hint list. `unbounded` works simultaneously in both readings. A failed certificate leaves the actual quality of the returned tape undecided. |

### A complete directory and a second allowance

- [Writer](../MathProofs/HasseJump/ExpressionCoreGridWriter.lean) proves `exponent_iff`. For connected families with degree bounded by a function of $k$, $C_k\le g(k)(n+1)^j$ for some $g$ exactly when size is bounded by a function of $k$ on $k>j$. Necessity follows from all $(j+1)$-subsets. Sufficiency uses bounded size above $j$ and the earlier degree estimate below or at $j$. `writer_size_iff` characterizes FPT writing of the entire optimum directory on the tree machine. `exceeds` and `no_writer` exclude this strategy on the surviving grids of variable side length (Section 11.86).
- [Exact](../MathProofs/HasseJump/ExpressionCoreGridExact.lean) keeps the initial hints at $B_e$ and adds an empty-trace test at $B_{J+a}$. For `Light` we require $k\le J$ and a two-step neighbourhood bound $R$ with $2^{kR+1}\le 2^{k^2}(n+1)^a$. `Light.few` and `certify` guarantee a positive test on connected light inputs. `widen_miss` and `sharpened` remove these inputs from the remaining task. For degree at most $D$, `light_fixed` allows $a=JD(D+1)$. In particular `light_tail` covers bounded grid side and arbitrary path length.
- [ExactParts](../MathProofs/HasseJump/ExpressionCoreGridExactParts.lean) works component by component (Section 11.87). `mixed_exact` synthesizes both tapes and supporting permutations in FPT time. When both the component and its profile quotient miss the first screen, the quotient must be light or its first search palette must fit the global minimum. If every quotient is light for fixed $J,a$, `polynomial` bounds running time plus tape size by a fixed polynomial on the numbered order alone.

### One phase suffices

Section 11.88 counts only forks whose two children are nonempty. A phase fixes the number of such ancestors modulo $r+1$, with $r$ fixed.

| Files | Role in the reduction |
|---|---|
| [Layers](../MathProofs/HasseJump/ExpressionCoreGridLayers.lean) | `marks` selects a phase. `total` and `sparse` give a choice with at most $\lfloor\max(0,n-1)/(r+1)\rfloor$ distinct supports. |
| [Union](../MathProofs/HasseJump/ExpressionCoreGridUnion.lean), [Recover](../MathProofs/HasseJump/ExpressionCoreGridRecover.lean) | `pts_expand` charges $r$ rounds of pairwise unions starting with the listed supports, the empty set and singletons. `rebuild` recovers the whole term as soon as one phase is covered. Empty operands and unary nodes consume no rounds. |
| [Sparse](../MathProofs/HasseJump/ExpressionCoreGridSparse.lean) | `fill` uses short and supplied hints at $B_e$ and the empty trace at $B_b$. `generated` charges the combined construction. `sparse_iff` works on any promise. `reduced_iff` equates unrestricted discovery with FPT generation on earlier survivors with $C_k>B_b$. On one small phase of one optimum, only hard $S$ with $C_{\rho(S)}>B_b$ require identification. The generator can output extra hints. `unassisted` covers the case where an empty list works. |
| [LayerRank](../MathProofs/HasseJump/ExpressionCoreGridLayerRank.lean), [Long](../MathProofs/HasseJump/ExpressionCoreGridLong.lean) | `subadditive` and `layers_low` propagate rank at most $u\ge1$ on a phase to rank at most $2^r u$ everywhere. `high_mark` forces a high rank in each phase of a large enough grid. For every fixed $e,\ell,b,r,L$, `long_required` gives arbitrarily large residual inputs forcing a hint on more than $L$ names in both readings. The grid size depends on these constants. |

The lower bounds leave open FPT generators using traces of unbounded length. See the [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-87-replays) and [verification record](../../VERIFY-196.md#tranche-87-checks).

## Tranche 88

**UNVERIFIED.** This is a map of source statements and their intended arguments. The [full audit](../HasseJumpAudit.lean) queues 175 new pairs of `#check` and `#print axioms`, two examples and one executable test. No new module or audit was built. See the [checks](../../VERIFY-196.md#tranche-88-checks) and [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-88-replays).

### Pendant paths and minimum palettes

Sections 11.90–11.91 of the [paper](../../preprints/hasse-jump-treewidth/paper.pdf) use `HasseJump.Clique.Search.Pendant`. The path starts at the attachment vertex $v_0$. The four retained edges end at $v_4$. Every later vertex is in the set `Ray.more`. Only $v_0$ can have neighbours outside the path.

| Module | Statement and role |
|---|---|
| [ExpressionPendantChoice](../MathProofs/HasseJump/ExpressionPendantChoice.lean) | `choose` finds a hit edge and a vertex untouched by the link. Its proof tests positions 1 and 4. |
| [ExpressionPendantCut](../MathProofs/HasseJump/ExpressionPendantCut.lean) | `without` replaces leaves by empty terms. `kept_fits` retains the same future links. `combine` checks a fork including its cross edges. |
| [ExpressionPendantContext](../MathProofs/HasseJump/ExpressionPendantContext.lean) | `Strip.Ready` and `Strip.Grown` carry the hypotheses and output through a context. `Ready.left` keeps the stem together. `Grown.forkLeft` restores a sibling. |
| [ExpressionPendantSite](../MathProofs/HasseJump/ExpressionPendantSite.lean) | `Strip.locate` extracts two usable colours when the current link hits the stem, including a repeated link. |
| [ExpressionPendantGrow](../MathProofs/HasseJump/ExpressionPendantGrow.lean) | `Strip.grow` descends to the last relevant link, assuming a local repair. `Strip.normalize` transfers a presentation to a guided one. |
| [ExpressionPendantSocket](../MathProofs/HasseJump/ExpressionPendantSocket.lean) | `Strip.splice` plugs a two-colour output into the term just below that link. The untouched vertex itself can disappear in the replacement. |
| [ExpressionPendantGuide](../MathProofs/HasseJump/ExpressionPendantGuide.lean) | `ListedTail` restricts nonsingletons to prefixes on selected names. `listed`, `directory_time` and `tapes` cover enumeration, cost and synthesis under `Promise`. |
| [ExpressionPendantPeel](../MathProofs/HasseJump/ExpressionPendantPeel.lean) | `extras` lists names beyond the fourth edge from the free tip back. `peel` identifies this prefix in the greedy order under arbitrary grid numbering. |
| [ExpressionPendantMixed](../MathProofs/HasseJump/ExpressionPendantMixed.lean) | `candidate_spec` preserves the previous upper bound on every input. `mixed_exact` permits different surviving component quotients to satisfy different sufficient conditions. |
| [ExpressionPendantPiece](../MathProofs/HasseJump/ExpressionPendantPiece.lean) | `third` and `extend` add one directed edge with a spare colour and retire the old tip. |
| [ExpressionPendantSuffix](../MathProofs/HasseJump/ExpressionPendantSuffix.lean) | `suffix_guided` and `suffix_piece` build the suffix in either reading with one distinguished vertex. |
| [ExpressionPendantRay](../MathProofs/HasseJump/ExpressionPendantRay.lean) | `Ray` records the precise neighbourhoods. `Ray.strip` supplies the context hypotheses on a numbered order. |
| [ExpressionPendantExact](../MathProofs/HasseJump/ExpressionPendantExact.lean) | `Ray.repair` and `Ray.guided` supply an optimum meeting the support constraint. `short_core` outputs a tape and a leaf order under `ShortCore`. |
| [ExpressionPendantGrid](../MathProofs/HasseJump/ExpressionPendantGrid.lean) | `grid_exact` applies the guide to `Corners`. `no_directory` excludes FPT writing of all low-rank sides on that same family on the tree machine. |
| [ExpressionPendantKernel](../MathProofs/HasseJump/ExpressionPendantKernel.lean) | `Ray.room` excludes two colours on the stem. `Ray.shorten` preserves feasibility at every palette on a partial support. `Shortens.preserves` and `kernel_iff` allow successive rays still present there. |

The two uses of the splice have different scope. The structural iteration keeps the original cover matrix and makes no assertion about simultaneous suffix constraints. Corollary 11.155 separately explains how to renumber, delete a single tip and undo arbitrary successive deletions in ordinary polynomial time. That implementation is written only.

The costed search tries all prefixes of the deterministic leaf order. It needs one prefix leaving at most $36k^2+4$ names and one optimum satisfying `ListedTail`, where $k$ denotes the minimum palette. The source of the bound on the squares is $h\le k$ for side $6h$, $h\ge3$. Neither the attachment, the side, the path length nor $k$ is an input. Tape length need not be minimum. Discovery without a promise remains open.

### Consecutive width questions

Section 11.18 uses `HasseJump.Frontier.Exact.Incidence.Coded.Growth`. A question carries only a budget $i$ and the canonical incidence order $Z$ for the next prefix. An existential witness specifies that $i$ is the preceding width floored at two. Unexposed names stay in the underlying graph as isolates.

| Module | Statement and role |
|---|---|
| [BagGrowthPrefix](../MathProofs/HasseJump/BagGrowthPrefix.lean) | `star` enlarges bags by one name. `initial_score`, `monotone_score`, `step_bound` and `full_iff` connect the floored widths to the original threshold. |
| [BagGrowthScan](../MathProofs/HasseJump/BagGrowthScan.lean) | `Input` and `Cursor` encode the promise and invariant. `scan_spec` and `correct` permit repeated questions when a step would exceed the trial budget. |
| [BagGrowthTime](../MathProofs/HasseJump/BagGrowthTime.lean) | `pts_probe`, `pts_commit`, `tick_time` and `visited` bound a step, including its argument and answer. |
| [BagGrowthFold](../MathProofs/HasseJump/BagGrowthFold.lean) | `scan_time` and `check_time` charge all steps in the strict fold. |
| [BagGrowthProjection](../MathProofs/HasseJump/BagGrowthProjection.lean) | `comparison_time` charges a feasible report at actual width at most $i+1$. `problem_of_time` converts the bound to FPT in $i$. |
| [BagGrowthTail](../MathProofs/HasseJump/BagGrowthTail.lean) | `covered_fpt` only requires the easy tests on positive questions. `hard_bounds` and `consecutive` describe the remaining promise `tail K`. |
| [BagGrowthQueries](../MathProofs/HasseJump/BagGrowthQueries.lean) | `requests` returns zero or one question. `extend_time`, `of_tail` and `to_tail` implement the restriction without requiring any off-promise behavior. |
| [BagGrowthJoint](../MathProofs/HasseJump/BagGrowthJoint.lean) | `decideAll` also handles budgets below two. `decision_iff` and `joint_iff` relate the restricted question to height-at-most-two decision and simultaneous optimum recovery. |

For any fixed $K$, the unresolved cases satisfy $i\ge K+3$, $a_i+2>(i+6)^{K+3}$ and $(a_i+2)^{i+1}>(|Z|+2)^{K+3}$, where $a_i$ is the largest inseparable retained set on $Z$. The new width is $i$ or $i+1$. The matching numerical examples on page 49 are written only. No general FPT solver for `tail K` is supplied.

## Tranche 89

**UNVERIFIED.** The ten modules below are drafts. The [full audit](../HasseJumpAudit.lean) queues 96 new pairs of name and axiom requests, two examples and one executable test. See the [static checks](../../VERIFY-196.md#tranche-89-checks) and [finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-89-replays).

### From clocked decisions to simultaneous recovery

Section 11.19 uses `HasseJump.Frontier.Exact.Incidence.Coded.Clock`. The input word is $1^i0\,1^N0$ followed by the row-major strict matrix. It carries no prefix witness. For a fixed exponent $d$ the clock runs for $(s(i)(N+1))^d$ steps, where $s(i)=2^{(i+1)^2}$ for `true` and $s(i)=(i+2)^{i+1}$ for `false`.

| Module | Statement and scope |
|---|---|
| [BagClockTape](../MathProofs/HasseJump/BagClockTape.lean) | `Program` has a pair of actions per state. `step` uses two finite bit lists, default rejection on missing rows and absorbing states 0 and 1. `pts_step` and `step_size` concern arbitrary configurations. |
| [BagClockRun](../MathProofs/HasseJump/BagClockRun.lean) | `run_size` bounds growth over an arbitrary number of ticks. `stable` preserves an early halt. `pts_run` and `pts_accepts` charge the full fold, including ticks after halting. |
| [BagClockWidth](../MathProofs/HasseJump/BagClockWidth.lean) | `pts_word` encodes a question. `pts_scale` bounds intermediate powers. `reply_time` uses `unpadPower` to charge the clock and answer for every table without supplied padding. |
| [BagClockJoint](../MathProofs/HasseJump/BagClockJoint.lean) | Given `Solves`, `answers` supplies the consecutive test. `residual_fpt` handles each fixed cutoff. `decision_time` charges the prefix scan and `report_spec`, `report_time` and `joint` transfer to both optima with a checked tape of $2n+1$ records. |
| [BagClockCells](../MathProofs/HasseJump/BagClockCells.lean) | `word_length`, `word_budget`, `word_size` and `word_cell` specify the serialization. `view_move`, `view_step` and `view_run` relate all observed cells to infinite streams. `solves_iff` restates the premise on streams. |

The premise `Solves` requires a correct halting computation by the deadline for **each** `Growth.Input`, including a negative answer. It covers the consecutive promise before the local screens. The written proof obtains the quadratic exponent from [Korhonen and Lokshtanov](https://arxiv.org/pdf/2211.07154#page=3) on the symmetric closure of the strict matrix. The drafts supply neither that algorithm's transition table nor a formal correctness proof for it. The sharper clock remains conditional even on paper.

### Height-two covers and palette thresholds

Section 11.94 uses `HasseJump.Clique.Bipartite`. The following are parts of the argument adapting [Balabán's construction](https://arxiv.org/abs/2612.33509). The directed result uses the earlier equality of the two minimum palettes at height at most two.

| Module | Statement and scope |
|---|---|
| [ExpressionBipartiteFork](../MathProofs/HasseJump/ExpressionBipartiteFork.lean) | `rectangle` derives forced edges from a crossing edge in a term context. `arrives` locates a distinguishing neighbour. `same_operand` and `together` force a group into one child given the two guards sharing anchor colours. |
| [ExpressionBipartiteCopies](../MathProofs/HasseJump/ExpressionBipartiteCopies.lean) | `split_bound` counts separated pairs in one direction. `six_classes` gives $6k$ given a cover by six ordered classes. `distinct`, `overlap` and `guard` give an anchor collision from fourteen distinguishable guards and 138 base colours at $k\le151$. |
| [ExpressionBipartiteArrival](../MathProofs/HasseJump/ExpressionBipartiteArrival.lean) | `extras` and `capacity` leave thirteen colours. `retained` bounds the losses given the extra colours paid. `appointment` uses ten arriving colours and four waiting ones to force equal tags and a simultaneous arrival. |
| [ExpressionBipartiteBins](../MathProofs/HasseJump/ExpressionBipartiteBins.lean) | A `Placement` fills all positions exactly once with no path edge crossing a block cut. `Placement.constant` and `Placement.load` put an item in a single block and give the block sum. `three` and `recover` use the strict size bounds to recover triples. |
| [ExpressionBipartiteTransfer](../MathProofs/HasseJump/ExpressionBipartiteTransfer.lean) | Assuming `Instance`, `gap` and `threshold` transfer the values 151 and 152 to both readings. `fixed_time` and `decide_gap` charge the reduction, tape generation and decision bit for a polynomial map with the two promised values. Only $g(151)\le151$ is required of the approximation bound. |

`Instance` assumes the 152-colour fallback, a 151-colour construction for a partition, and that any presentation using at most 151 colours uses at least 151 and yields a placement. Constructing the full graph and deriving those obligations, NP-completeness, bit simulation of the tree machine and the separate attached-forest theorem of §11.93 are written only. No complexity class separation is claimed.

## Tranche 90

**PARTIAL · Lean UNVERIFIED.** Ten drafts in the [umbrella](../MathProofs/HasseJump.lean) add 85 paired name and axiom requests, two examples and two IO tests to the [full audit](../HasseJumpAudit.lean). The [checks](../../VERIFY-196.md#tranche-90-checks) are static and finite. The last full kernel replay predates tranches 88–90.

### Load words and co-occurrence

Section 13 of the [paper](../../preprints/hasse-jump-treewidth/paper.pdf#page=188) uses `HasseJump.Frontier.Profile`. Two words compare when repetitions can make the first pointwise at most the second. This comparison can keep an accepting join even when shortening changes the set of sums.

| Module | Statement and scope |
|---|---|
| [BagProfileAlign](../MathProofs/HasseJump/BagProfileAlign.lean) | `Below.trans` composes alignments. `append`, `shift` and `cap` handle concatenation, uniform shifts and capacity. `Same.repeat_two`, `shortcut` and `context` handle the two local edits inside a word in both directions. |
| [BagProfileJoin](../MathProofs/HasseJump/BagProfileJoin.lean) | `SumPath.swap`, `replaceLeft` and `replaceBoth` lift a comparison through a path of pairwise sums. |
| [BagProfileSums](../MathProofs/HasseJump/BagProfileSums.lean) | `mem_generate` and `mem_sums` characterize the executable enumeration and its capacity filter. `sums_replace` and `sums_iff` give output comparison and equivalence of feasibility. |
| [BagProfileBounds](../MathProofs/HasseJump/BagProfileBounds.lean) | `Reduced.left_inj` and `recover_left` handle a side of the minimum. `Typical.length_le` gives $2K+1$. `summary`, `unique` and `card_le` bound a directory of nonempty reduced words by $(K+1)4^{K+1}$. |
| [BagProfileReduce](../MathProofs/HasseJump/BagProfileReduce.lean) | `choice_iff` and `shorten_spec` justify the first available edit in index order. `reduce_spec`, `reduce_length` and `reduce_join` give a reduced representative, its bound and preservation of fitting joins. The Python table uses a suffix rule. |
| [BagProfilePivot](../MathProofs/HasseJump/BagProfilePivot.lean) | `together` records co-occurrence in bags. `clique_bag` and `clique_bound` place any nonempty clique in a bag and bound its size. `pivot` uses the subtree of a connected component and its exterior contacts. No maximal completion is assumed. |

### Producing and checking reports

These modules use `HasseJump.Frontier.Exact.Incidence.Coded`, with subnamespaces `Direct` and `Review`.

| Module | Statement and scope |
|---|---|
| [BagProfileExtract](../MathProofs/HasseJump/BagProfileExtract.lean) | `Direct.candidates` and `subtree` supply the recursion for a saved relation realizing `together`. `write_spec` gives a valid $2n+1$ record tape. `report_checked` needs optimal width and a correct decision function. |
| [BagProfileFamily](../MathProofs/HasseJump/BagProfileFamily.lean) | `Direct.Realizes` specifies pair incidences on valid names. `pairs_eq`, `fromBags_spec` and `fromBags_checked` take numerical bag lists with no ordering requirement or tree edges at run time. `pts_pairs` and `pts_tape` charge pair generation and tape extraction. |
| [BagProfileReview](../MathProofs/HasseJump/BagProfileReview.lean) | `Review.first` retains the old verdict. `budget_bound` bounds the extra query even on a false report. `width_iff`, `both_iff` and `dominates_iff` identify the third bit and the conjunction. `joint_checked` uses a correct decision function. `exhaustive_joint` uses `Atoms.least` without an FPT time claim. |
| [BagProfileReviewCost](../MathProofs/HasseJump/BagProfileReviewCost.lean) | `Review.pts_prepare`, `pts_finish` and `useReply_time` compose with the earlier review. `check_time` assumes a machine run with a polynomial bound in `b q.1 + csize q` for monotone `b`. The result is polynomial in `Q (universeIndex w) + (b (5*(w+1)) + csize x)` for the actual width `w`. |

The [direct replay](../../research/reports/2026-11-29-hasse-jump-treewidth/jump_width_witness_replay.py) uses the extracted tape for the list as well. The Lean report reuses `jumpResult` separately. Producing a realizing family by the full guide and profile computation, maintaining all tree transitions and proving the FPT time bound remain written only. See the [two recovery routes](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-90-replays).

## Tranche 91

**PARTIAL, all 29 new modules UNVERIFIED.** [Section 14](../../preprints/hasse-jump-treewidth/README.md#tranche-91) gives the written algorithm. The [audit](../HasseJumpAudit.lean) queues 264 new names, three examples and two IO blocks. See the [verification record](../../VERIFY-196.md#tranche-91-checks) for the static checks and the [eight finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-91-replays).

### Entry points for width decisions

In `HasseJump.Frontier.Exact.Corridor`, `trial P k h` searches with a limit of $2h-1$ internal path vertices and checks a short tape. `joint P h` searches increasing budgets, uses the successful width table for the tape and reuses `jumpResult` for the list. The joint Python replay uses the recovered tape for both tasks.

| Module | Draft statement and dependencies |
|---|---|
| [BagDetourExact](../MathProofs/HasseJump/BagDetourExact.lean) | `supported` removes the input decomposition premise. `wide_trial`, `wide_width` and `wide_joint` use $h=n+1$ and the last uses the exhaustive reviewer. `exact_trial`, `measured_width` and `exact_joint` accept the tighter geometric premise. |
| [BagDetourDecision](../MathProofs/HasseJump/BagDetourDecision.lean) | `graph_iff` reads the covers. `directory_length` and `directory_size` bound the coded boundary list. `trial_sound` holds for any cutoff. `firstWidth_eq` and `joint_checked` need coverage only at the optimum. `pts_trial` assumes a cost for generating the directory. |
| [BagDetourPanel](../MathProofs/HasseJump/BagDetourPanel.lean) | `Covers` requires subsets of bags in one hidden decomposition. `Frame.key_mem` locates a job by two boundaries and two indices. `split` keeps both children indexed. |
| [BagDetourTable](../MathProofs/HasseJump/BagDetourTable.lean) | `present` proves existence in the iterated bank. `sound` uses `shortBit` even on incompatible rows. `complete` uses `Covers`. `checked` takes an optimal budget and a correct independent reviewer. |
| [BagDetourCost](../MathProofs/HasseJump/BagDetourCost.lean) | `table_length` and `table_size` bound the bank. `pts_table`, `pts_run` and `pts_accepts` are relative to a supplied directory. |

### Why the directory covers one decomposition

These modules implement the second argument of §14.3. All names below use `HasseJump.Frontier.Detour` except `Corridor.rebuild`. The proof may minimize over relations. The search does no such minimization.

| Module | Draft role |
|---|---|
| [BagDetourEnvelope](../MathProofs/HasseJump/BagDetourEnvelope.lean) | `Envelope` requires a symmetric extension, bounded cliques and a pivot in every connected region touching a clique. `Stable` respects separations at every such clique. |
| [BagDetourSplit](../MathProofs/HasseJump/BagDetourSplit.lean) | `half_connected` and `half_touches` preserve access to a pivot on a closed side. `Envelope.divide_ok` deletes crossing pairs. |
| [BagDetourStable](../MathProofs/HasseJump/BagDetourStable.lean) | `envelope_of_bags` starts at co-occurrence. `Envelope.stabilize` minimizes the pair count. `stable_exists` combines the two. |
| [BagDetourMaximal](../MathProofs/HasseJump/BagDetourMaximal.lean) | `Stable.pair` gives links by colouring components after removing the other clique members. `Envelope.extend` rules out a full component at a maximal clique. |
| [BagDetourRebuild](../MathProofs/HasseJump/BagDetourRebuild.lean) | `Corridor.rebuild` constructs a tree of cliques using pivots, then transfers those bags to its prefix forest. |

### Prefixes and path search

These modules also use `HasseJump.Frontier.Detour`. A prefix keeps the original names and isolates the other vertices.

| Module | Draft role |
|---|---|
| [BagDetourSearch](../MathProofs/HasseJump/BagDetourSearch.lean) | `search` branches on undeleted interior names. `Target`, `complete`, `card_search` and `visits_le` separate coverage, output size and total visits. |
| [BagDetourSearchSpec](../MathProofs/HasseJump/BagDetourSearchSpec.lean) | `Finds` specifies the path finder. `witnesses_iff` and `target_iff` relate single restorations to the branch invariant. `kept` filters outputs. |
| [BagDetourSearchPath](../MathProofs/HasseJump/BagDetourSearchPath.lean) | `layers` grows routes to a fixed terminal. `seen` and `shortest` characterize the table. `Route.trim` removes repeated names. |
| [BagDetourSearchPathCuts](../MathProofs/HasseJump/BagDetourSearchPathCuts.lean) | `finds_residual` and `disconnected_iff` separate a length failure from disconnection. `mem_separators`, `minimal_separators` and `card_separators` treat one pair. |
| [BagDetourCenter](../MathProofs/HasseJump/BagDetourCenter.lean) | `region_bag` finds a common bag for pairwise intersecting connected regions in a forest of bags. |
| [BagDetourCenterSide](../MathProofs/HasseJump/BagDetourCenterSide.lean) | `Side.center` thickens contact sets and derives one terminal near every contact set from local metric bounds and a small-diameter decomposition. |
| [BagDetourCenterPaths](../MathProofs/HasseJump/BagDetourCenterPaths.lean) | `via` combines the two sides through a restored vertex. `witnesses` and `retained` transfer the short paths to the search. |
| [BagDetourLink](../MathProofs/HasseJump/BagDetourLink.lean) | `linkBit_iff` tests links through a prescribed interior. `Link.insert_cases` and `Link.exit` split links at added vertices and first exits. |
| [BagDetourCuts](../MathProofs/HasseJump/BagDetourCuts.lean) | `card_cuts` sums over terminal pairs. `minimal_of_mem_cuts` gives soundness. `mem_cuts` uses `FullSides` for nonempty cuts. |
| [BagDetourWide](../MathProofs/HasseJump/BagDetourWide.lean) | `mem_cuts_wide` uses a simple path when $n\le 2h-1$. |
| [BagDetourCandidate](../MathProofs/HasseJump/BagDetourCandidate.lean) | `Candidate.minimal` gives a separator on a component shore. `shrink` minimizes a prescribed cut for a separated pair. |
| [BagDetourPrefix](../MathProofs/HasseJump/BagDetourPrefix.lean) | `Candidate.inside` and `Candidate.outside` justify the unique inherited row or generation from one or two small separators. |
| [BagDetourDirectory](../MathProofs/HasseJump/BagDetourDirectory.lean) | `build_mem` covers small candidates. `build_card` bounds additive growth. `boundaries_mem` and `boundaries_card` pass to subsets. |

### Witnesses on paths of a profile tree

These are local results for §13 in `HasseJump.Frontier.Profile`.

| Module | Draft role |
|---|---|
| [BagProfileMarkCut](../MathProofs/HasseJump/BagProfileMarkCut.lean) | `Mark.Cut.replace` transports one cut through a load comparison. `Mark.Cut.lift` cuts the underlying list. |
| [BagProfileMark](../MathProofs/HasseJump/BagProfileMark.lean) | `Mark.options_length` bounds two cuts. `realize`, `pull`, `feasible_iff` and `reduce_iff` treat repeated marks and both endpoint flags. |
| [BagProfileBlock](../MathProofs/HasseJump/BagProfileBlock.lean) | `Block.Grid` records real positions. `grid_of_path` and `lift_sums` restore labels after comparison of loads. |
| [BagProfileBlockJoin](../MathProofs/HasseJump/BagProfileBlockJoin.lean) | `Block.realize` takes unions with a common mask, preserves containment and connected occurrences and bounds loads. |
| [BagProfileBlockCell](../MathProofs/HasseJump/BagProfileBlockCell.lean) | `Block.Fits.cases` gives seven moves. `cell` skips emission on a target-only step. |
| [BagProfileBlockTable](../MathProofs/HasseJump/BagProfileBlockTable.lean) | `Block.keys_length` bounds the suffix grid. `solve_iff` decides feasibility. `reconstruct` recovers an actual union path. |

**Remaining proof obligations.** For the faster cutoff the local distance hypotheses still need to be derived from induced cycles. The guide computation of the longest induced cycle, the complete cost of directory generation, the reductions of Corollary 14.5 and the global profile tree transitions remain written only. The wide decision statement has an input-dependent base and supplies no sharper uniform FPT bound. No theorem in this tranche has been kernel checked.

## Tranche 92

**UNVERIFIED.** The [full audit source](../HasseJumpAudit.lean) requests 72 pairs of `#check` and `#print axioms`, two examples and an IO test on a four-cycle. None of these new requests has run. The [paper](../../preprints/hasse-jump-treewidth/paper.pdf#page=201) and [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-92-replays) have separate status.

### Reading the decision statements

In `HasseJump.Frontier.Exact.Corridor`, `panel_iff` uses arbitrary supplied separator lists along one vertex order. `patch_iff` generates the lists from a radius and a centre budget under a packing hypothesis. `rank_joint` uses binary tests at the optimum. `census_joint` instead requires lists with correct weighted totals and individually valid members. Both return the three review bits and the $2n+1$ record count, assuming a correct independent reviewer. `fallback_joint` takes only the order, sets the centre budget to $n$, takes radius zero and uses exhaustive review. This fallback does not give a fixed-parameter time bound.

The following modules use `HasseJump.Frontier.Detour.Patch` except for the recovery statements above. In code `r` is the number of centres per side, `e` counts exceptional coordinates and `d` is the radius in each side. In the paper $r=e+1$ suffices under the cycle hypothesis.

| Module | What the draft establishes |
|---|---|
| [BagPatchPath](../MathProofs/HasseJump/BagPatchPath.lean) | `finds` scans pairs until one bounded path is found. `leaves_complete` permits a different pair for each restoration. `probe_visits` includes the final probes. |
| [BagPatchNet](../MathProofs/HasseJump/BagPatchNet.lean) | `Packed.cover` takes maximal distant contacts. `last_contact` extracts the final edge of a link. `Net.restores` concatenates the routes and trims them to at most $2d+1$ interior vertices. |
| [BagPatchCuts](../MathProofs/HasseJump/BagPatchCuts.lean) | `options` generates sets of at most $r$ vertices. `proposal_mem` needs a pair of full sides for each small separator. `proposals_card` bounds even the unfiltered list by $(n+1)^{2r}(2d+1)^k$. |
| [BagPatchPrefix](../MathProofs/HasseJump/BagPatchPrefix.lean) | `Along` follows the insertion order from right to left. `includes` compares arbitrary proposals with the old wide generator. `bank_mem` and `bank_card` transfer coverage and size to a directory. |
| [BagPatchRank](../MathProofs/HasseJump/BagPatchRank.lean) | `Trace.factor` cancels chosen cycle columns given the two matrix identities. `Trace.tests` supplies binary tests, `Tests.packed` restricts their product to an identity matrix and `RankBound.packing` covers both sides. |
| [BagPatchDecision](../MathProofs/HasseJump/BagPatchDecision.lean) | `panel_covers` uses one supported decomposition. `scan_eq` and `recover_checked` need coverage at the optimum alone. The generated variant and the wide fallback reuse `jumpResult`. |
| [BagPatchCensus](../MathProofs/HasseJump/BagPatchCensus.lean) | `two_sides` and `weight_bounds` give positive multiplicity. `Certified.enough` excludes omissions and `certified_iff` identifies the list with the wide family. `census_joint` transfers to recovery. |

**Still on paper.** The fast guide recurrence and unranking do not occur in the definition of `reference`, which uses the older wide search. Neither the graph construction of `Trace` nor the balanced order, cycle exchanges or the full machine time bound has a Lean proof. The numerical tape table still has a cost proof relative to a supplied directory. See the [checks](../../VERIFY-196.md#tranche-92-checks).

## Tranche 93

**UNVERIFIED.** The [audit source](../HasseJumpAudit.lean) adds 46 pairs of `#check` and `#print axioms` requests, including 30 theorems, two further examples and one IO block. No new request has run. See [§16](../../preprints/hasse-jump-treewidth/paper.pdf#page=208) for the written results and [the checks](../../VERIFY-196.md#tranche-93-checks) for the memory limit and replay evidence.

**What the recovery statements assume.** In `HasseJump.Frontier.Exact.Corridor`, `Compatible` asks for the existence of a decomposition whose bags pass the predicate. The algorithm receives no such tree. For `selected_iff`, feasibility must imply compatibility at that budget. For `selected_joint`, compatibility and coverage of the prefix lists are needed only at the optimum. Soundness excludes earlier false positives. The joint statements require a complete order without repetitions and a correct independent reviewer. They give all three review bits and a tape length of $2n+1$.

Most modules use `HasseJump.Frontier.Detour.Select`. The decision and recovery modules use `Corridor`, and the directions module uses `HasseJump.Frontier.Profile.Arrow`.

| Module | Scope of the draft |
|---|---|
| [BagSelectPrefix](../MathProofs/HasseJump/BagSelectPrefix.lean) | `Supplies` requires only small minimal separators in one hereditary family. `selected_rows` carries the predicate through insertion and the two-separator rule. `selected_bank` includes the subsets of each qualifying candidate. |
| [BagSelectBags](../MathProofs/HasseJump/BagSelectBags.lean) | `within_bag` uses subtree intersection in the original tree, treating the empty clique separately. `maximal_kept` preserves membership on expanding a clique in the stabilized relation to a maximal candidate. |
| [BagSelectDecision](../MathProofs/HasseJump/BagSelectDecision.lean) | `selected_cover` rebuilds a covered decomposition. `selected_iff` and `selected_joint` pass to width decision and recovery. |
| [BagSelectLayout](../MathProofs/HasseJump/BagSelectLayout.lean) | `Linked` is the weaker cut inequality used for descent. `linked_down` gives heredity. `Layout.near` puts all but $b$ members of a set of size greater than $3b$ in one leaf. The induction permits overlapping children whose union is the parent. |
| [BagSelectLists](../MathProofs/HasseJump/BagSelectLists.lean) | `offers` allows surplus sets, even outside a prefix. For $m$ blocks of size at most $p$, `offers_card` gives $(n+1)^{3b}+m(p+1)^k(n+1)^b$. `Layout.supplies` gives coverage for every order. |
| [BagSelectCensus](../MathProofs/HasseJump/BagSelectCensus.lean) | `counted_iff` tests equality to the filtered wide search by individual checks and equality of weighted sums. `Layout.counted` specializes to `nearBit`. |
| [BagSelectRecovery](../MathProofs/HasseJump/BagSelectRecovery.lean) | `layout_length` bounds the directory. `layout_iff` and `layout_joint` use the explicit lists. `counted_joint` takes certified lists. All three correctness statements assume the requisite decomposition with linked bags. |
| [BagProfileArrow](../MathProofs/HasseJump/BagProfileArrow.lean) | Given tree distance laws, `Local.fixed`, `closer`, `convex` and `uniform` control the nonempty set of fixed points of a direction map on a finite nonempty tree. `Local.meet` obtains a common fixed point when the maps never point across an edge in opposite directions. |

**Remaining steps.** The parameter $b$ denotes $t$ in the paper. The argument minimizing the numbers of large bags to obtain linked bags remains on paper. The fast count uses disjoint blocks and counts outsiders at forget steps. The draft uses a filtered wide search as a reference. The direction laws cover local consistency only. Guide construction, the complete leaf procedures with witness recovery and the end-to-end time bound still lack Lean proofs.

## Tranche 94

**Lean verified on nibbles.** The fresh build compiled the 87 drafts of [tranches 88](#tranche-88)–[93](#tranche-93), the new module below, the umbrella and the three audit roots with Lean 4.35.0 at `-M24576` inside the lane's 12 GiB limit. The 29 repaired drafts are listed under [Repairs](#tranche-94-repairs). See the [checks](../../VERIFY-196.md#tranche-94-checks) for the build log, the axiom sweep and the limits of the evidence. No kernel replay was run. The unrestricted sharper bound remains open.

### The selected cuts as a disjoint union

Section 16.1 counts the selected cuts of size above `3b` separately per block. The module uses `HasseJump.Frontier.Detour.Select`.

| Module | Scope |
|---|---|
| [BagSelectDisjoint](../MathProofs/HasseJump/BagSelectDisjoint.lean) | `Apart` requires pairwise disjoint blocks. `Near.unique` shows that a cut of size above `3b` with at most `b` names outside one block has no second such block. `near_iff_split` divides the selected cuts into `Small` cuts and cuts `Charged` to a block. `filter_near`, `sum_filter_near`, `card_filter_near` and `total_split` give the selected family, its weighted sum, its count bound and the census weights of any prefix as the small cuts plus one disjoint part per block. Weights and candidate families are arbitrary. |

The [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-94-replays) checks the identity for every family of disjoint blocks through six names and on all labelled graphs through five vertices with layouts from recursive bisection.

### Repairs to the earlier drafts

The first fresh compile of each module below failed. The repairs keep the statements, apart from the two renamed declarations.

| Modules | Change |
|---|---|
| BagDetourSearch, BagDetourSearchSpec | `Finset.ssubset_iff_subset_ne` names the Finset form. |
| BagDetourSearchPath | The indexed fetch closes by the identity on values. |
| BagGrowthFold, BagGrowthProjection, BagProfileReviewCost | The composed functions are named or unfolded before `M.comp`. The budget bound factors through the product of the two factors. |
| BagGrowthTail, BagGrowthQueries | The existentials use two binders. |
| BagPatchPath, BagPatchNet | The probe is reduced before the case analysis. The empty pool member uses the filter and powerset lemmas. |
| BagProfileAlign | `Below.trans` is proved by equations on the three lengths. A right step of the second comparison becomes a right step of the result with the same first comparison. The earlier cases for this step did not type check. |
| BagProfileJoin | `SumPath.replaceLeft` is proved the same way. After a left step the second word keeps its head and the comparison takes a left step. |
| BagProfileBounds, BagProfileReview, BagProfileSums | The adjacent values are named, the projections are reduced, and the empty enumeration uses the equation lemmas. |
| BagProfileExtract, BagProfileMarkCut, BagProfileMark, BagProfileBlockCell, BagProfileBlockTable | The completion tree is unfolded by rewrite with the block folded, the classical decision procedures are in scope, the key product uses the `×ˢ` notation, and the empty case analysis is parenthesized. `Copies.below` is renamed `Copies.toBelow`; structural recursion reserves the first name. |
| BagDetourRebuild | The classical decision procedures of the completion modules are in scope. |
| BagSelectDecision, BagSelectLayout | `Detour.Patch.bank` is qualified against the table bank of the enclosing namespace. The descent closes at the full region. |
| ExpressionPendantPiece, ExpressionPendantMixed, ExpressionPendantSuffix | Names after substitution, the qualified hint generator and the left subtraction lemma. |
| ExpressionPendantRay, ExpressionPendantGrid, ExpressionPendantKernel | `Ray.strip` takes the length hypothesis once. Path positions compare by value. The constructor sets have fresh names and `Shortens.preserves` is renamed `shortens_preserves`. |

**Remaining steps.** The linked decomposition, guide construction, the complete leaf procedures, the fast counts and the end-to-end time bounds remain written arguments. The build ran at the default trust level, so the imports were not rechecked by the kernel. The continuous integration runs for this pull request have stayed queued.

## Tranche 108

[Theorem 16.35](../../preprints/hasse-jump-treewidth/paper.pdf#page=263) supplies the missing implication from a feasible width to compatible choices. Both readers decide exact width on a linked guide covering the symmetric graph. They use minimum mask prices. The arbitrary-degree reader also needs its generated alphabet at each node. A smaller supplied alphabet can still omit a required intermediate target.

The modules below use the prefix `HasseJump.Frontier.Detour.Leaf.Port` except for the final reports. See the [build and kernel checks](../../VERIFY-196.md#tranche-108-checks).

### One reference tree for all guide edges

In `Interior.Weave`, choose one open-linked feasible tree. At each edge project it to the interface with the simultaneous load allowance. Inductively find a record comparing below this projection. Several extra copies may be needed at one position before all inputs can descend. An arbitrary positive load on a right padding tip can invalidate comparison composition, as illustrated by the [finite check](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-108-replays).

| Module | Scope |
|---|---|
| [BagLeafWeaveCompare](../MathProofs/HasseJump/BagLeafWeaveCompare.lean) | `compare_into` composes two comparisons if the final target has zero load at every empty-mask terminal on a right edge. |
| [BagLeafWeaveProfile](../MathProofs/HasseJump/BagLeafWeaveProfile.lean) | `profile_padded` proves this property for retained projections. `profile_mono` lifts pointwise load increases. |
| [BagLeafWeaveAdvance](../MathProofs/HasseJump/BagLeafWeaveAdvance.lean) | `Matches` permits an inactive input only against a terminal. `advance` gives either a legal successor move or a strictly shorter input at a copy. |
| [BagLeafWeaveTwig](../MathProofs/HasseJump/BagLeafWeaveTwig.lean) | `Twig` remembers the old seen set through deletion of a branch that introduces no new local name. `play_pair` joins surviving branches. |
| [BagLeafWeavePair](../MathProofs/HasseJump/BagLeafWeavePair.lean) | `join_twigs` checks both ports and the rounded output under independent bounds on the input charges. |
| [BagLeafWeaveCopies](../MathProofs/HasseJump/BagLeafWeaveCopies.lean) | `align_position` aligns two runs of extra copies. `copy_out` compares each repeated output to the reference. |
| [BagLeafWeaveRestrict](../MathProofs/HasseJump/BagLeafWeaveRestrict.lean) | `restrict_edge` preserves activity. `match_child` handles an inactive slot below a dropped edge by linkedness. |
| [BagLeafWeaveBranch](../MathProofs/HasseJump/BagLeafWeaveBranch.lean) | `branch` uses the child response when needed and deletes a redundant successor while preserving the port tests. |
| [BagLeafWeaveProject](../MathProofs/HasseJump/BagLeafWeaveProject.lean) | `responds` projects a single tree to one local scan with arbitrary smaller incoming profiles and valid rounding allowances. |
| [BagLeafWeaveLimits](../MathProofs/HasseJump/BagLeafWeaveLimits.lean) | `room_at` instantiates the allowances at the minimum prices. `leaf_limit` compares the exact loads in a restriction to the reference. |
| [BagLeafWeaveLabel](../MathProofs/HasseJump/BagLeafWeaveLabel.lean) | `labelled` retains the exact projected target before shortening. `exact_offer` gives a clean catalogue entry below it at the same root. |
| [BagLeafWeaveComplete](../MathProofs/HasseJump/BagLeafWeaveComplete.lean) | `project_certificate` inducts on the guide. `certificate_iff`, `search_iff` and `search_none` characterize both outcomes for a covering linked guide. |

### From any number of inputs to a single decomposition

[Lemma 16.34](../../preprints/hasse-jump-treewidth/paper.pdf#page=262) is the direction from a certificate to a tree. The `Many` reader includes hidden branches, inactive slots, repetitions and either position of a sole surviving successor. The network constructed from ordinary guide bags needs no binary conversion.

| Module | Scope |
|---|---|
| [BagLeafManyCompare](../MathProofs/HasseJump/BagLeafManyCompare.lean) | `trial_sound`, `trial_complete`, `compareOut_iff` decide the outgoing comparison with one more than the sum of fork counts as depth. |
| [BagLeafManyPeel](../MathProofs/HasseJump/BagLeafManyPeel.lean) | `peelList` peels a list of independent blocks and passes two aligned vectors to the common continuation. |
| [BagLeafManyFrame](../MathProofs/HasseJump/BagLeafManyFrame.lean) | `Face.restrict`, `Face.cross`, `frame`, `Frame.choice` separate arbitrary input families and control the joint root charge even for repeated copies. |
| [BagLeafManyAttach](../MathProofs/HasseJump/BagLeafManyAttach.lean) | `Joint.raise`, `Face.meet`, `extend_names`, `Joint.extend` put back one input copy and its actual branch, keeping all covering bags. |
| [BagLeafManyBlank](../MathProofs/HasseJump/BagLeafManyBlank.lean) | `hung_names`, `hung_keep`, `hung_ok`, `empty` attach all padding realizations at the empty root of an absent successor. |
| [BagLeafManyCore](../MathProofs/HasseJump/BagLeafManyCore.lean) | `Joint.output`, `Rule.gate`, `Rule.combine`, `joinCore` join the two common successors even when one or both disappear on output. |
| [BagLeafManyRule](../MathProofs/HasseJump/BagLeafManyRule.lean) | `fire`, `Armed.supply` align the supplied realizations with the assembled projections and fit the output. |
| [BagLeafManyScan](../MathProofs/HasseJump/BagLeafManyScan.lean) | `mem_roots`, `rule`, `accepted`, `runTree`, `arm` compile the first successful discovery tree into a reconstruction procedure. |
| [BagLeafManyRead](../MathProofs/HasseJump/BagLeafManyRead.lean) | `local_read`, `Joint.whole`, `together` produce a linked realization of the entire site graph, preserving every input and local bag up to enlargement. |
| [BagLeafManyVector](../MathProofs/HasseJump/BagLeafManyVector.lean) | `mem_vectors`, `vectors_length`, `vectors_sum` enumerate finite products with exact multiplicities and weights. |
| [BagLeafManyDirectory](../MathProofs/HasseJump/BagLeafManyDirectory.lean) | `directory_length`, `transfer`, `mem_solve` prove completeness relative to the output alphabet for prescribed inputs. |
| [BagLeafManyCount](../MathProofs/HasseJump/BagLeafManyCount.lean) | `batch_weight`, `count`, `count_bound` prove the cubic bound across all generated input tuples before removing duplicates. |
| [BagLeafManyGuide](../MathProofs/HasseJump/BagLeafManyGuide.lean) | `mem_moves`, `mem_offers`, `pickMove`, `records_iff` compute all successful targets exactly for finite certificates, from degree zero upwards. |
| [BagLeafManySearch](../MathProofs/HasseJump/BagLeafManySearch.lean) | `read`, `search_iff`, `search_sound`, `width` extract one witness down the guide and prove width for a network covering all names. |
| [BagLeafManyBudget](../MathProofs/HasseJump/BagLeafManyBudget.lean) | `records_nodup`, `records_subset`, `available_weight`, `available_bound` bound the total directory sizes for the actual child lists. |
| [BagLeafManyRose](../MathProofs/HasseJump/BagLeafManyRose.lean) | `Rose.Covers.child`, `Rose.Covers.separates`, `Rose.build` derive site conditions and construct the typed network from ordinary linked bags covering the graph. |
| [BagLeafManySupport](../MathProofs/HasseJump/BagLeafManySupport.lean) | `Found` retains a finite supporting list over the alphabet. `Found.one` and `Found.two` combine such lists. |
| [BagLeafManyAlignment](../MathProofs/HasseJump/BagLeafManyAlignment.lean) | `align_all` advances one extra copy while the other inputs wait, decreasing total remaining fork count. `boundaries` preserves the mask union. |
| [BagLeafManyPacking](../MathProofs/HasseJump/BagLeafManyPacking.lean) | `packed_step` applies the binary script bound to an auxiliary cell carrying the sum of all input loads. `listed` certifies intermediate outputs. |
| [BagLeafManyJoin](../MathProofs/HasseJump/BagLeafManyJoin.lean) | `joint_step` verifies the vector test, compares raw and compressed outputs in both directions and composes into the padded reference. |
| [BagLeafManyPosition](../MathProofs/HasseJump/BagLeafManyPosition.lean) | `pays` applies the simultaneous allowance to a tuple of smaller inputs. `repeat_position` reconstructs the step at an extra copy. |
| [BagLeafManyRespond](../MathProofs/HasseJump/BagLeafManyRespond.lean) | `project_pair` descends at every input once copies align. `answers` allows any finite family including zero inputs. |
| [BagLeafManyComplete](../MathProofs/HasseJump/BagLeafManyComplete.lean) | `outputs_eq` identifies the generated alphabet. `available` lifts the local responses to the network. `exact_width` characterizes `decideWidth`. |
| [BagLeafManyCharge](../MathProofs/HasseJump/BagLeafManyCharge.lean) | `guarded_child` propagates the cut from a site to its children. `node_bound` applies the cubic directory bound to the actual child records and minimum prices. |

The last eight `Many` modules above use `Many.Converse`. For the empty top interface the cut condition holds automatically. At a site with local bag `U`, parent interface `S` and child interfaces `Sᵢ`, the directory lengths summed over actual child tuples are bounded by `2^(90 (|U| + (|S|+1)^3 + Σᵢ (|Sᵢ|+1)^3))`. This counts cells before testing. Both reports give an optimal extension and a width-optimal tape of length `2n+1`. If bounded binary guide search fails, the single bag of all names is still available.

| Module | Scope |
|---|---|
| [BagLeafWeaveOptima](../MathProofs/HasseJump/BagLeafWeaveOptima.lean) | In `HasseJump.Frontier.Exact.Corridor`, `fromTrials_both` takes the first successful width. `compactReport_both` uses an automatically chosen binary guide and `roseReport_both` a supplied guide of arbitrary degree. |

### Machine cost at a binary fork

[Lemma 16.33](../../preprints/hasse-jump-treewidth/paper.pdf#page=261) begins with separately priced and indexed lists. In `Discovery.Numbered.Program.Local`, the machine generates the transition dictionary, compact directory, numbered rules and first labelled tapes. The charge is polynomial in the coded input size for the whole fork. Preparing the inputs, searching for guides, assembling the global witness and charging both optimization passes remain open for this algorithm.

| Module | Scope |
|---|---|
| [BagLeafTraceMasks](../MathProofs/HasseJump/BagLeafTraceMasks.lean) | `Lists.sub`, `Lists.agree`, `permits_eq`, `pts_permits` implement mask and graph conditions with membership scans, allowing repetitions in concatenations. |
| [BagLeafTracePins](../MathProofs/HasseJump/BagLeafTracePins.lean) | `pin_live`, `next_eq`, `incoming_eq`, `pts_incoming` check presence, repeated or advancing unary steps on either side, and ordered binary steps even for repeated subtrees. |
| [BagLeafTraceSwitch](../MathProofs/HasseJump/BagLeafTraceSwitch.lean) | `dictionary_bound`, `entry_mem`, `charge_eq`, `pts_charge`, `pts_hit` bound and query the shared output dictionary, including rounding. |
| [BagLeafTraceCells](../MathProofs/HasseJump/BagLeafTraceCells.lean) | `listed`, `equal_iff`, `graph_iff`, `outgoing_iff` compare compact cells and verify the dictionary lookup with inactive children replaced by zero. |
| [BagLeafTraceTests](../MathProofs/HasseJump/BagLeafTraceTests.lean) | `check_eq`, `correct`, `pts_equal`, `pts_check` discharge both semantic and machine hypotheses of the earlier local compiler. |
| [BagLeafTraceDirectory](../MathProofs/HasseJump/BagLeafTraceDirectory.lean) | `generate_eq`, `query_eq`, `query_tree`, `query_time` construct the compact list in the exact order of its five factors and return a first postorder tape for any queried cell. |
| [BagLeafTraceRoots](../MathProofs/HasseJump/BagLeafTraceRoots.lean) | `mem_records`, `records_iff`, `record_tree`, `records_time` filter for both incoming roots and the full seen set, retaining all successful local outputs and their first witnesses. |
| [BagLeafTraceBracket](../MathProofs/HasseJump/BagLeafTraceBracket.lean) | `testPair_eq`, `pts_choices`, `pts_shorten` compute the ordered bracket list and shorten a load word. |
| [BagLeafTraceWeights](../MathProofs/HasseJump/BagLeafTraceWeights.lean) | `fold_prune`, `fold_size`, `pts_reduce`, `pts_compress` bound the code size during shortening and implement rank compression and decoding. |
| [BagLeafTraceHeaders](../MathProofs/HasseJump/BagLeafTraceHeaders.lean) | `form_iff`, `extend_eq`, `produce_eq`, `pts_produce` compute the exact output form from saved descendant indices and exposed words. |
| [BagLeafTraceDictionary](../MathProofs/HasseJump/BagLeafTraceDictionary.lean) | `compatible_eq`, `build_eq`, `pts_build` construct the whole output dictionary from header data and allowed load lists. |
| [BagLeafTracePrices](../MathProofs/HasseJump/BagLeafTracePrices.lean) | `allowed_eq`, `prepare_eq`, `pts_prepare` generate the sorted load lists and dictionary inputs from a single list of priced headers. |
| [BagLeafTraceMachine](../MathProofs/HasseJump/BagLeafTraceMachine.lean) | `restore_eq`, `machine_iff`, `machine_success`, `pts_machine`, `machine_time` put these steps together, computing the full answer over arbitrary finite local directories from separate indexed lists. |
| [BagLeafTraceFork](../MathProofs/HasseJump/BagLeafTraceFork.lean) | `process_iff`, `combine_iff`, `fork_iff`, `combine_time` combine all pairs of separately supplied child offers and obtain the precise parent offer set in polynomial time at one fork. |

### One split tree for several thresholds

[Lemma 16.36](../../preprints/hasse-jump-treewidth/paper.pdf#page=265) in `Price.Nested` gives the width identity through all eligible splits. Guide recovery on the terminal pieces assumes an almost-clique at each expensive intersection in the improved graph, or an almost-clique subset separating each opposite pair there. Persistence for general eligible intersections, efficient choice of splits and the unrestricted sharper simultaneous bound remain open in Lean.

| Module | Scope |
|---|---|
| [BagLeafLayoutProject](../MathProofs/HasseJump/BagLeafLayoutProject.lean) | `Projection.start`, `Projection.fibres`, `Projection.comp` compose total maps, including retired names, and preserve adjacency in both directions between distinct surviving images. |
| [BagLeafLayoutDonors](../MathProofs/HasseJump/BagLeafLayoutDonors.lean) | `Donors.fibres`, `Donors.projection` contract one disjoint connected set per exception simultaneously. |
| [BagLeafLayoutParts](../MathProofs/HasseJump/BagLeafLayoutParts.lean) | `Eligible.reserve`, `Eligible.donors`, `Piece.project` derive the minor map for every chain of splits from full-component counts, including nonfull children. |
| [BagLeafLayoutPull](../MathProofs/HasseJump/BagLeafLayoutPull.lean) | `Projection.almost`, `Projection.pullEdge`, `Projection.pullLink` preserve almost-cliques on surviving images and lift avoiding walks between prescribed preimages. |
| [BagLeafLayoutStop](../MathProofs/HasseJump/BagLeafLayoutStop.lean) | `two_parts`, `Exhausted.path`, `Screened.whole`, `Piece.screened_layout` convert a separating image into an eligible split and dispense with the no-split assumption using pairwise separators. |
| [BagLeafLayoutPressure](../MathProofs/HasseJump/BagLeafLayoutPressure.lean) | `contact_bound`, `double_bound`, `contact_conflict` show disjoint adjacent connected sets outside a clique cannot both touch at least k of its names at width k. |
| [BagLeafLayoutSafety](../MathProofs/HasseJump/BagLeafLayoutSafety.lean) | `costly_boundary`, `almost_block`, `Almost.preserve` exclude a forced edge crossing an almost-clique cut even above the improvement budget. |
| [BagLeafLayoutResult](../MathProofs/HasseJump/BagLeafLayoutResult.lean) | `Admissible.screened`, `Piece.layout`, `Eligible.shrinks`, `Piece.terminal` derive a layout with parameters 3a,m for every terminal piece and prove strict descent. |
| [BagLeafLayoutGlue](../MathProofs/HasseJump/BagLeafLayoutGlue.lean) | `collect_parts`, `Eligible.width` join completed child decompositions along the common separator, proving the maximum identity at a split. |
| [BagLeafLayoutMaximum](../MathProofs/HasseJump/BagLeafLayoutMaximum.lean) | `improve_trial`, `terminal_width` characterize every width threshold up to the improvement budget using the terminal pieces. |
| [BagLeafLayoutGuide](../MathProofs/HasseJump/BagLeafLayoutGuide.lean) | `add_isolates`, `Piece.guide` attach all retired names as singleton blocks and prove success of executable guide search at 3a,max(1,m). |
| [BagLeafLayoutCalls](../MathProofs/HasseJump/BagLeafLayoutCalls.lean) | `Eligible.charge`, `Eligible.budget` charge missing ordered pairs uniquely to children, paying for one incoming edge per child. |
| [BagLeafLayoutSweep](../MathProofs/HasseJump/BagLeafLayoutSweep.lean) | `Sweep.exists_tree`, `Sweep.count`, `Sweep.trial`, `Sweep.guides` prove that one split tree suffices for all lower width thresholds, has at most 1+2q nodes for q missing unordered pairs and supports guide recovery at all leaves under the promise. |

## Tranche 107

The modules below are under `HasseJump.Frontier.Detour.Leaf.Port`. See the [verification record](../../VERIFY-196.md#tranche-107-checks) and the [new lemmas](../../preprints/hasse-jump-treewidth/paper.pdf#page=257).

### Direct binary reconstruction

In `Interior.Weave` an offer consists of a target and the root of a tree realizing it. In the direction from a successful scan to a tree there is no containment filter on the second or outgoing intersection. Every binary guide here must be linked and cover the symmetric graph for a global width conclusion.

| Module | Scope |
|---|---|
| [BagLeafWeavePeel](../MathProofs/HasseJump/BagLeafWeavePeel.lean) | `peel` inducts through hidden branches and repetitions. `transport` carries a supplied realization through a target comparison. |
| [BagLeafWeaveSocket](../MathProofs/HasseJump/BagLeafWeaveSocket.lean) | `mount_slots` keeps both successors even if one or both are hidden on output. `mount_copy` restores an attachment at a copy or a terminal. |
| [BagLeafWeaveFeed](../MathProofs/HasseJump/BagLeafWeaveFeed.lean) | `Feed` lets a padding realization carry private branches. `Divide` splits an input at its last copy and tracks the covering bags. |
| [BagLeafWeaveDetect](../MathProofs/HasseJump/BagLeafWeaveDetect.lean) | `detect_sound` and `detect_complete` recognize realizations on the supplied tree. |
| [BagLeafWeaveAdapt](../MathProofs/HasseJump/BagLeafWeaveAdapt.lean) | `adjust` searches by descending in the tree or target. Every trial preserves linkedness, names and the root. |
| [BagLeafWeaveFit](../MathProofs/HasseJump/BagLeafWeaveFit.lean) | `fit_realizes` proves success within one plus the combined fork counts. `request` fits a supplied tree to a projected expansion. |
| [BagLeafWeaveGrowth](../MathProofs/HasseJump/BagLeafWeaveGrowth.lean) | `fit_growth` bounds additional forks by the target fork count and preserves each original bag verbatim. `fit_fixed` gives equality on a realization. |
| [BagLeafWeaveRoute](../MathProofs/HasseJump/BagLeafWeaveRoute.lean) | `foldFeed` sets aside one branch per step. `last_copy` assigns both successors, reversing the order for a sole right survivor. |
| [BagLeafWeaveRegions](../MathProofs/HasseJump/BagLeafWeaveRegions.lean) | `feed_side` restricts shared names to the seen set. `Frame.choice` charges only private additions to the union bag. |
| [BagLeafWeaveAttach](../MathProofs/HasseJump/BagLeafWeaveAttach.lean) | `Joint.extendLeft` and `Joint.extendRight` restore each side while preserving connectivity, coverage up to enlargement and the output comparison. |
| [BagLeafWeaveCore](../MathProofs/HasseJump/BagLeafWeaveCore.lean) | `joinedGate` separates local names from private ones. `joinCore` assembles both input forks and the local fork at one position. |
| [BagLeafWeaveRule](../MathProofs/HasseJump/BagLeafWeaveRule.lean) | `fire` applies both folds at one rule, restores the held branches and realizes the shortened outgoing target. |
| [BagLeafWeaveRead](../MathProofs/HasseJump/BagLeafWeaveRead.lean) | `runTree` compiles a successful local derivation into an operation on the two inputs. `together` executes it on the first read, including inactive padding. |
| [BagLeafWeaveGuide](../MathProofs/HasseJump/BagLeafWeaveGuide.lean) | `contains_old` embeds all earlier offers. `sound` works at an arbitrary subtree with its boundary conditions. `width` concludes treewidth at the top. |
| [BagLeafWeaveOrder](../MathProofs/HasseJump/BagLeafWeaveOrder.lean) | `word_prefix` gives unique decoding of a target prefix. Sorting the combined key deterministically orders offers. |
| [BagLeafWeavePick](../MathProofs/HasseJump/BagLeafWeavePick.lean) | `childRecords` chooses a compatible pair, then `chooseCell` selects the first matching cell in the supplied list. |
| [BagLeafWeaveDirect](../MathProofs/HasseJump/BagLeafWeaveDirect.lean) | `read` queries the directional reader only at leaves. `solveGuide_spec` relates its optional result to acceptance and checks the returned tree. |
| [BagLeafWeavePlay](../MathProofs/HasseJump/BagLeafWeavePlay.lean) | `Plays.support` puts any finite tree of passing local tests in a finite list. `compact_iff` removes this list and the clock from the criterion. |
| [BagLeafWeaveSearch](../MathProofs/HasseJump/BagLeafWeaveSearch.lean) | `certificate` and `Certificate.accept` give the two directions for the compact list. `search_spec` uses computed minimum prices. |
| [BagLeafWeaveOrigin](../MathProofs/HasseJump/BagLeafWeaveOrigin.lean) | `solve_origin` traces the selected leaf trees and first local derivations into a single output, keeping all their bags up to enlargement. |

### Reading a local derivation on the tree machine

| Module | Scope |
|---|---|
| [BagLeafTraceSize](../MathProofs/HasseJump/BagLeafTraceSize.lean) | `Interior.positions_pool` bounds the first read by the number of distinct cells. Ancestors use earlier discoveries on descent and sibling regions are disjoint. |
| [BagLeafTraceReplay](../MathProofs/HasseJump/BagLeafTraceReplay.lean) | `Discovery.Numbered.Trace.backtrack_eq` reads the right child first and prepends instructions, producing left-first postorder with arities. |
| [BagLeafTraceTime](../MathProofs/HasseJump/BagLeafTraceTime.lean) | `recover_eq` returns the exact tape or a negative with an empty tape. `recover_time` bounds the coded table computation on arbitrary inputs. |
| [BagLeafTraceCompile](../MathProofs/HasseJump/BagLeafTraceCompile.lean) | `Program.make_eq` numbers and filters every ordered alternative, preserving duplicates and first indices under the stated comparison and test hypotheses. |
| [BagLeafTracePipeline](../MathProofs/HasseJump/BagLeafTracePipeline.lean) | `lookup_eq` and `lookup_time` compose generation and recovery from an ordered coded list. The time claim requires polynomial programs for equality and the local predicate. |
| [BagLeafTraceDecode](../MathProofs/HasseJump/BagLeafTraceDecode.lean) | `decode_recover` reconstructs the exact first ordered tree by a postorder stack fold. Binary instructions pop the right child first. |
| [BagLeafTraceLabels](../MathProofs/HasseJump/BagLeafTraceLabels.lean) | `render_eq`, `render_tree` and `render_time` charge the labelled tape and prove it decodes to the same tree with every cell replaced by its code. |

### Local bounds and a conditional layout

| Module | Scope |
|---|---|
| [BagLeafMany](../MathProofs/HasseJump/BagLeafMany.lean) | `Many.simultaneous` uses one feasible tree for every finite family disjoint outside the local bag. Incoming charges may vary below their allowances. |
| [BagLeafManySlots](../MathProofs/HasseJump/BagLeafManySlots.lean) | `choices_bound` counts an incoming generated record with a slot, including inactivity, repetitions and padding. |
| [BagLeafManySize](../MathProofs/HasseJump/BagLeafManySize.lean) | `directory_bound` charges a separate cube for each intersection. It counts candidates before testing. |
| [BagLeafManyBlock](../MathProofs/HasseJump/BagLeafManyBlock.lean) | `Block.connected` and `Block.fits` verify interval preservation and capacity when shorter supplied blocks repeat their last bags. |
| [BagLeafLayoutCut](../MathProofs/HasseJump/BagLeafLayoutCut.lean) | `Price.Nested.Sep.minor_guard` transports the separator through connected fibres. `pack_fork` combines three crossing bounds. |
| [BagLeafLayoutChoice](../MathProofs/HasseJump/BagLeafLayoutChoice.lean) | `assigned_apart` and `unassigned_local` validate descent using the least ordered cuts. |
| [BagLeafLayoutMinor](../MathProofs/HasseJump/BagLeafLayoutMinor.lean) | `minor_layout` places representatives in the original bags and bounds a block by the size of its host. |
| [BagLeafLayoutHost](../MathProofs/HasseJump/BagLeafLayoutHost.lean) | `Undivided.layout` obtains the host and a layout with crossing bound `3a` from a minor map and the condition at every unaffordable edge. |

**Scope.** A binary rejection rules out the specified certificates when using the compact list. Deriving a certificate from every feasible optimum remains open. The machine proof still needs the concrete profile primitives, initial list generation, global search, tree assembly and the optimization passes. Producing the layout hypotheses by splitting, full many-input composition and the unrestricted sharper bound remain open.

## Tranche 106

The modules below, except for one flow lemma file, are under `HasseJump.Frontier.Detour.Leaf.Port`. See the [verification record](../../VERIFY-196.md#tranche-106-checks) and the [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-106-replays).

### Generating the local list

| Module | Scope |
|---|---|
| [BagLeafEdit](../MathProofs/HasseJump/BagLeafEdit.lean) | `Edit.edits` charges changes to two decreasing sets. `fresh_sum` divides the parent's available names between active children. |
| [BagLeafPack](../MathProofs/HasseJump/BagLeafPack.lean) | `Edit.pack` bounds the total cost of each derived output, including the initial edits. The bound uses a shared budget for the two subtrees. |
| [BagLeafGenerate](../MathProofs/HasseJump/BagLeafGenerate.lean) | `Edit.mem_heads` enumerates a superset from an empty mask. A unary group supplies its own padding. A binary group enumerates ordered splits of the remaining budget. |
| [BagLeafGenerateSize](../MathProofs/HasseJump/BagLeafGenerateSize.lean) | `Edit.heads_bound` counts the list before removing duplicates, allowing any bound on the prices of subsets of the output boundary. |
| [BagLeafMask](../MathProofs/HasseJump/BagLeafMask.lean) | `masks` uses sublists of sorted boundary names. `mem_masks` and `masks_length` give coverage and exact length. |
| [BagLeafCompact](../MathProofs/HasseJump/BagLeafCompact.lean) | `Edit.length_bound` bounds the filtered product with both input slots. `transfer` preserves a given derivation and `solve_eq` proves equality of all admitted root states with the exhaustive scan for fixed inputs. This allows different first derivations. |

For local bag $U$, output boundary size $a$ and price bound $\mu$, the factor apart from input slots is $4^{|U|}b^D$ with $D=\max(1,a)(4a+2)+a$ and $b=2(\mu+1)+2a+(2\mu+2)4^{2\mu+2}(1+D)$. The [generation time argument](../../preprints/hasse-jump-treewidth/paper.pdf#page=252) is written. The length bound alone does not charge empty recursive calls.

### Cut prices and the least pair

| Module | Scope |
|---|---|
| [BagLeafPrice](../MathProofs/HasseJump/BagLeafPrice.lean) | `Price.Blocks` excludes surviving walks between open sides. `Blocks.ordered` and `blocks_of_ordered` convert between deletions and ordered cuts. |
| [BagLeafPriceFlow](../MathProofs/HasseJump/BagLeafPriceFlow.lean) | `Price.optimum` returns a disjoint witness of minimum additional size after any mask. Endpoints may be deleted. `price_anti` and `price_adhesion` bound all prices. |
| [BagLeafPriceGuide](../MathProofs/HasseJump/BagLeafPriceGuide.lean) | `Price.simultaneous` gives the strict-majority allowances on the whole guide. |
| [BagLeafPriceTable](../MathProofs/HasseJump/BagLeafPriceTable.lean) | `Price.cached_eq` recovers the correct price from a table of $2^a$ rows. `table_work` counts residual arc inspections and unwinds. Network construction and table lookup are separate. |
| [BagLeafNested](../MathProofs/HasseJump/BagLeafNested.lean) | `Price.Nested.Opt.exchange` uses meet and join of ordered separations. `First.nested` and `First.opposite` control comparable and disjoint regions. |
| [BagLeafNestedFlow](../MathProofs/HasseJump/BagLeafNestedFlow.lean) | `HasseJump.Frontier.Detour.Guide.Flow.run_least` places the final source shore inside every minimum source shore. |
| [BagLeafNestedPrice](../MathProofs/HasseJump/BagLeafNestedPrice.lean) | `choose_first` reads the least optimal pair at the empty mask. `choose_nested` and `choose_opposite` apply the order laws to the executable choice. |
| [BagLeafNestedImprove](../MathProofs/HasseJump/BagLeafNestedImprove.lean) | `choose_improve` and `price_improve` show that improvement preserves both the pair and the cost when the empty-mask price fits the width guess. |

### Machine computation of first predecessors

| Module | Scope |
|---|---|
| [BagLeafJournal](../MathProofs/HasseJump/BagLeafJournal.lean) | `Discovery.Numbered.journal` computes its own round bound. `journal_iff` identifies the first enabled alternative on first discovery. `journal_complete` identifies every written identifier with a derivable state. |
| [BagLeafJournalTime](../MathProofs/HasseJump/BagLeafJournalTime.lean) | `journal_unique` handles duplicates in a compiled table. `journal_time` proves polynomial running time on the tree machine given the coded table. It includes recomputing prefixes. |

### Joint witnesses and a restricted guide scan

| Module | Scope |
|---|---|
| [BagLeafComposeStep](../MathProofs/HasseJump/BagLeafComposeStep.lean) | `Interior.expand_row` handles hidden branches, genuine terminals and single active successors in either position. |
| [BagLeafComposeOutput](../MathProofs/HasseJump/BagLeafComposeOutput.lean) | `output_admits` and `output_root` realize the shortened outgoing profile on the local graph. |
| [BagLeafComposeInput](../MathProofs/HasseJump/BagLeafComposeInput.lean) | `projected_roots` realizes both complementary projections of the same local derivation with the prescribed local root. |
| [BagLeafComposeLift](../MathProofs/HasseJump/BagLeafComposeLift.lean) | `synchronize_supply` aligns a supplied realization with the other side while preserving covering bags up to enlargement and bounding the forks. |
| [BagLeafComposeJoin](../MathProofs/HasseJump/BagLeafComposeJoin.lean) | `compose_inputs` permits either supplied input separately. Independent alignments need not yield a common witness. |
| [BagLeafComposeCharge](../MathProofs/HasseJump/BagLeafComposeCharge.lean) | `combined_fit` bounds the combined root size using the rule, the two child charges and the outgoing allowance. |
| [BagLeafComposeFork](../MathProofs/HasseJump/BagLeafComposeFork.lean) | `relay_fork` joins both supplied witnesses when the local root contains the second and outgoing intersections. The first input may have a nontrivial profile. |
| [BagLeafComposeGuide](../MathProofs/HasseJump/BagLeafComposeGuide.lean) | `guideRecords` stores the target together with the actual combined root. `guide_sound` and `guide_width` prove soundness for positive answers on linked binary guides with the required coverage. |
| [BagLeafComposeReader](../MathProofs/HasseJump/BagLeafComposeReader.lean) | `offered` uses the compact list and computed prices. `readOffer_iff` and `read_top` recover a witness by running the directional reader over the entire induced region for the specified pair. This can change internal bags. |

The filter at every fork can discard feasible solutions. Unrestricted composition, completeness and direct joint reconstruction from stored attachments remain open. The machine bounds still need rule generation, reconstruction and the full algorithm. The passage from nested cuts to layouts, the split search and the arbitrary-degree guide are written arguments. The unrestricted sharper bound remains open.

## Tranche 105

**PARTIAL · Lean verified on nibbles, kernel replay passed.** These eighteen modules live under `HasseJump.Frontier.Detour.Leaf.Port`. The [paper](../../preprints/hasse-jump-treewidth/paper.pdf#page=245) gives the mathematical arguments. The [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-105-replays) exercise complete nested joins, including attachments. See the [build and audit record](../../VERIFY-196.md#tranche-105-checks).

### Rounding and propagation

| Module | Scope |
|---|---|
| [BagLeafMajority](../MathProofs/HasseJump/BagLeafMajority.lean) | `Slack.smaller_le` bounds the smaller private part of a linked bag by an auxiliary cut after deleting the mask. `majority_step` charges slack to a strict majority only, so a different price can be used at each mask. The cut itself is supplied. |
| [BagLeafCompress](../MathProofs/HasseJump/BagLeafCompress.lean) | `Slack.compress_spec` shortens in ranks and decodes to an allowed word comparable in both directions. `Head.unary_spec` exposes the first group so a same-mask unary edge can prepend a load without parsing the descendants. |
| [BagLeafConsume](../MathProofs/HasseJump/BagLeafConsume.lean) | `Interior.consume_spec` reads an input expansion when neither, one or both successors are active. A sole right successor moves to the first position. Only a nonterminal can repeat. |
| [BagLeafSend](../MathProofs/HasseJump/BagLeafSend.lean) | `Interior.rounded_spec` uses the local capacity test before subtraction. `send_spec` compares the rounded target with its shortened version in both directions. The allowance depends on the mask. |

### One local directory and its first derivations

| Module | Scope |
|---|---|
| [BagLeafDiscovery](../MathProofs/HasseJump/BagLeafDiscovery.lean) | `Discovery.run` retains old reads at each scan. `read_builds` reads a labelled derivation and `mem_run` identifies the keys after $D$ rounds with all finite derivations for a system with $D$ distinct states. |
| [BagLeafInterior](../MathProofs/HasseJump/BagLeafInterior.lean) | `Interior.test` uses the same ordered successors for the graph checks, both inputs and the outgoing record. `mem_roots` requires both input roots, including on empty adhesions. `output_spec` gives the two local comparisons at a successful rule. |
| [BagLeafInteriorRead](../MathProofs/HasseJump/BagLeafInteriorRead.lean) | `Interior.replay` projects both actual expansions from the same selected read and establishes validity of the exposed output group. |
| [BagLeafInteriorRows](../MathProofs/HasseJump/BagLeafInteriorRows.lean) | `unshortened_rows` compares the entire rounded output before any shortening with the stored record. For every symmetric test graph the full row sets coincide. `unshortened_roots` gives equality of all possible roots for the selected read. |
| [BagLeafInteriorTree](../MathProofs/HasseJump/BagLeafInteriorTree.lean) | `Interior.first_of_build` supplies decreasing round indices for the earlier credit proof. `scan_bound` gives a linked tree covering the local graph within capacity and at most $D\max(1,|U|)$ positions before padding. |

### Generating a complete reference directory

| Module | Scope |
|---|---|
| [BagLeafInteriorDepth](../MathProofs/HasseJump/BagLeafInteriorDepth.lean) | `drops` bounds the two boundary counts on descent. Equality forces the same mask. `split_drop` makes both inequalities in level strict at a split with two active children. |
| [BagLeafInteriorLayer](../MathProofs/HasseJump/BagLeafInteriorLayer.lean) | `bounded` limits the depth of the nonterminal groups to the level plus one. It also recovers the exposed mask and checks each word. |
| [BagLeafInteriorAlphabet](../MathProofs/HasseJump/BagLeafInteriorAlphabet.lean) | `mem_alphabet` proves that the exhaustive enumeration finds every record at the given depth bound, sorting the sparse words and listing both tails in order. |
| [BagLeafInteriorSlots](../MathProofs/HasseJump/BagLeafInteriorSlots.lean) | `within_next` confines every active input to a rooted subtree of the original target. |
| [BagLeafInteriorDirectory](../MathProofs/HasseJump/BagLeafInteriorDirectory.lean) | `transfer` copies a derivation, preserving its labels and round. `mem_solve` proves that the one computed list for two fixed input targets gives exactly the union of the root states over all lists. |

### Cost of an explicit rule table

| Module | Scope |
|---|---|
| [BagLeafNumbered](../MathProofs/HasseJump/BagLeafNumbered.lean) | `Discovery.Numbered.interior_iff` compiles the rules using first list indices. The numerical scan agrees with finite derivability even with duplicate entries. |
| [BagLeafNumberedTime](../MathProofs/HasseJump/BagLeafNumberedTime.lean) | `closure_time` gives a machine bound polynomial in the explicit numbered table and round budget. Filtering the input rows bounds all intermediate lists, including on cyclic inputs. |
| [BagLeafNumberedSize](../MathProofs/HasseJump/BagLeafNumberedSize.lean) | `compile_bound` counts one list of at most $1+M+M^2$ rules per input state, with at most two identifiers per rule. The coded size is $O((M+1)^4)$. |

### Recovering exceptions

[BagLeafMultiway](../MathProofs/HasseJump/BagLeafMultiway.lean) proves `Multiway.recover`. Given disjoint regions linking their representatives to all remaining exceptions, a separating deletion no larger than the set of exceptions equals that set when the regions outnumber the exceptions by at least two. The proof counts the regions hit by the deletion. It assumes the representatives and links have been supplied.

**Boundary of the claims.** The reference list is exhaustive. Efficient construction of the smaller directory, the full realization and comparison induction over the guide, executable joint attachment recovery in Lean and charging the entire computation remain open. The mask encoding and the multiway separator algorithm of [Theorem 16.25](../../preprints/hasse-jump-treewidth/paper.pdf#page=249) are written arguments. The unrestricted sharper simultaneous bound remains open.

## Tranche 104

At this checkpoint the final module, `BagLeafArrowTest`, and the aggregate audit were still pending. See the [successor checks](../../VERIFY-196.md#tranche-105-checks).

All thirty modules live under `HasseJump.Frontier.Detour.Leaf`. Two comparisons have different conclusions. `Port.mem_jointRoots` gives **every possible root** after joining two induced subgraphs that cover the edges. `Mark.Frame.test_iff` gives **existence of a root** on a fixed expansion. The latter permits moving a component off the retained positions, which can change the root.

### Paired profiles at the last join

Take a symmetric Boolean graph on $L\cup R$, with both ends of each edge on at least one side, and use the full intersection as boundary. Set $K=k+1$ and $h=\max(1,a)(2a+1)$ for $a=|L\cap R|$.

| Module | Result in `Port` |
|---|---|
| [BagLeafPort](../MathProofs/HasseJump/BagLeafPort.lean) | `align` refines two expansions of compatible targets. Each extra copy adds just one fork on the other side. Terminals cannot repeat. |
| [BagLeafDual](../MathProofs/HasseJump/BagLeafDual.lean) | `pairs` and `mem_pairs` use the complementary load word, reserving zero on both sides at padding. `Dual.shorten` preserves the two full root sets. |
| [BagLeafDualCode](../MathProofs/HasseJump/BagLeafDualCode.lean) | `tape_append` gives unique parsing with a suffix. `shapes_card` bounds the shape choices by $(2\cdot 2^a+2)^{2h+1}$. |
| [BagLeafDualBounds](../MathProofs/HasseJump/BagLeafDualBounds.lean) | `probes_card` uses a factor $((K+1)4^{K+1})^h$ for both targets together. `probes_volume` bounds forks of either by $h(2K+1)$. |
| [BagLeafStretch](../MathProofs/HasseJump/BagLeafStretch.lean) | `lift_fixed` stretches a realization while preserving its root, names, running intersections and a host for each original bag. |
| [BagLeafOverlay](../MathProofs/HasseJump/BagLeafOverlay.lean) | `Joined.fork` unions corresponding bags. `Joined.hide` restores an attachment from one input without requiring the other input to have a matching attachment. |
| [BagLeafSynchronize](../MathProofs/HasseJump/BagLeafSynchronize.lean) | `zip_fixed` and `Mate.synchronize` give a common tree preserving all old bags by containment. With $f,g$ input forks and $d$ unexpanded target forks the result has at most $f+g-d$ forks. |
| [BagLeafProjectPair](../MathProofs/HasseJump/BagLeafProjectPair.lean) | `projects` splits one normalized candidate. The first load is exact, the second is bounded by its complement. Both restrictions use the same retained positions. |
| [BagLeafTwoSides](../MathProofs/HasseJump/BagLeafTwoSides.lean) | `split_candidate` gives completeness. `jointRoots_eq` identifies the result with the unrestricted output bags. `joint_width` applies when the union is the entire graph. |
| [BagLeafPairedReader](../MathProofs/HasseJump/BagLeafPairedReader.lean) | `test_iff` uses the directional oracles. `read_hit` recovers two receipts and `read_result` bounds the size of a joint realization. Constructing that joint tree is existential in Lean. |
| [BagLeafPortCost](../MathProofs/HasseJump/BagLeafPortCost.lean) | `First.bound` charges productive steps to nonempty disjoint private sets. Given strictly decreasing discovery numbers below $D$, at most $D\max(1,|U|)$ positions unfold, excluding padding. |

### The load alphabet

A linked optimum can budget its unused space once at each fork. This concerns the loads on the restrictions of its bags. Arbitrary feasible profiles can disappear after rounding.

| Module | Result in `Port.Slack` |
|---|---|
| [BagLeafSlack](../MathProofs/HasseJump/BagLeafSlack.lean) | `loads` uses the two ends of an interval of free capacity. `roundUp_le` preserves comparison against an allowed upper bound. |
| [BagLeafSlackCut](../MathProofs/HasseJump/BagLeafSlackCut.lean) | `heavy_outside` turns the separation inequality into a bound on the other side. `bound_pair` accounts for unused capacity at most once. |
| [BagLeafSlackGuide](../MathProofs/HasseJump/BagLeafSlackGuide.lean) | `fork_amount` splits the exact private count. `composes` accepts any two inputs bounded by their offers at every guide node. |
| [BagLeafSlackRead](../MathProofs/HasseJump/BagLeafSlackRead.lean) | `read_bounds` brackets the recursive charge. `all_guides` chooses one feasible decomposition before quantifying over its bags and all admissible guides. |
| [BagLeafSlackWords](../MathProofs/HasseJump/BagLeafSlackWords.lean) | `mem_sparse` characterizes the enumeration by ranks. Typical words have length at most $4a+3$, with at most $(2a+2)4^{2a+2}$ choices. |

### The arrow criterion on a fixed expansion

Use `Mark.frame_exists` first to get a finite tree metric for the target. Then `Mark.Frame.test_iff` equates existence of the prescribed assignment to a full row of the fixed table. Each passing assignment realizes its own root. The complete direction minimizes the number of distinct retained names. This weaker minimization suffices because deleting an entire component that meets the retained set lowers that count.

| Module | Result in `Mark` |
|---|---|
| [BagLeafArrowAttach](../MathProofs/HasseJump/BagLeafArrowAttach.lean) | `insert_piece` inserts a hidden tree at a retained host, including under earlier grafts. |
| [BagLeafArrowPieces](../MathProofs/HasseJump/BagLeafArrowPieces.lean) | `untouched` and `Ready.next` keep covered names outside the retained set closed under adjacency into the covered set. Each new component is still entirely absent. |
| [BagLeafArrowSound](../MathProofs/HasseJump/BagLeafArrowSound.lean) | `Rules.covers` obtains real edge coverage from the ban on opposed arrows. `Rules.sound` installs each missing component once, even with several eligible hosts. |
| [BagLeafArrowTree](../MathProofs/HasseJump/BagLeafArrowTree.lean) | `Indexing.linked` derives running intersections from convex real occurrences. `Indexing.accepts` certifies the proposed root, and `root_mem` transports it across an expansion. |
| [BagLeafArrowFlow](../MathProofs/HasseJump/BagLeafArrowFlow.lean) | `orient` and `unique_flow` give the unique local directions to a nonempty convex set of occupied positions. |
| [BagLeafArrowExpose](../MathProofs/HasseJump/BagLeafArrowExpose.lean) | `Witness.hide_row` exposes the proposed host in the full tree and clips to the host and one component. |
| [BagLeafArrowTrace](../MathProofs/HasseJump/BagLeafArrowTrace.lean) | `traces` projects every bag into a retained bag. `lost` locates a boundary-free component for every absent name. |
| [BagLeafArrowReduce](../MathProofs/HasseJump/BagLeafArrowReduce.lean) | `Witness.reduce` removes a component from the retained set, trims the full tree and grafts back the component at the deletion bag. |
| [BagLeafArrowOccupied](../MathProofs/HasseJump/BagLeafArrowOccupied.lean) | `Witness.minimize` gives a reduced witness. `Reduced.interval` shows that all eligible neutral positions form an interval in the tree metric. |
| [BagLeafArrowDirect](../MathProofs/HasseJump/BagLeafArrowDirect.lean) | `Witness.direct` derives the prescribed marks from the reduced witness. The graph fixes the occupied set at every position. |
| [BagLeafArrowMetric](../MathProofs/HasseJump/BagLeafArrowMetric.lean) | `weld_metric` joins two tree metrics across one edge, checking the unique step towards each root. |
| [BagLeafArrowSpan](../MathProofs/HasseJump/BagLeafArrowSpan.lean) | `weld_interval` proves convexity across the join. `atFork_index` combines both child indexings with a new root. |
| [BagLeafArrowFrame](../MathProofs/HasseJump/BagLeafArrowFrame.lean) | `frame_exists` gives a single finite indexing, valid for every linked assignment on the target independently of the graph or loads. |
| [BagLeafArrowTest](../MathProofs/HasseJump/BagLeafArrowTest.lean) | `Frame.test_iff` proves the equivalence. `Prescribed.component` gives the same direction to all names of a component and `Prescribed.forced` points towards every occurrence of its boundary names. |

**Scope.** The fixed table already decides existence. The proof does not implement a separate arrow search. [The paper](../../preprints/hasse-jump-treewidth/paper.pdf) extends the load calculation to a whole guide and splits the improved graph at almost-clique separators. These algorithms and their costs remain written. Outstanding Lean work includes interior joins with an outgoing profile, executable joint reconstruction and the link from discovery numbers and table operations to actual machine time. The unrestricted sharper simultaneous bound remains open. See [finite checks](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-104-replays) and the [build record](../../VERIFY-196.md#tranche-104-checks).

## Tranche 103

The count operates on a linked binary guide covering the symmetric graph and all names. Its blocks must be pairwise disjoint. The counter accepts any induced set and any list of fixed bits, including contradictory ones. In `HasseJump.Frontier.Detour.Select`, start at `Colour.count_eq` for the multiplicity of a conditioned family and `Colour.index_inverse` for both directions of the rank bijection. The [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-103-replays) and [checks](../../VERIFY-196.md#tranche-103-checks) distinguish this procedure from the direct reader of predecessor intervals in Python.

### From triples to stored rows

| Module | Result |
|---|---|
| [BagSelectColour](../MathProofs/HasseJump/BagSelectColour.lean) | `mem_fullParts` and `mem_triples_iff` replace growth by edge closure, contact, disjointness and absence of a proper nonempty closed subset. |
| [BagSelectTrace](../MathProofs/HasseJump/BagSelectTrace.lean) | `joinTraces_eq` glues closed subsets precisely by matching their boundary masks. Two nonemptiness flags retain invisible components. `wholeBit_iff` gives connectivity. |
| [BagSelectTraceBound](../MathProofs/HasseJump/BagSelectTraceBound.lean) | `expandTraces_eq` uses the visible partition, a nonempty bit and a bit for an invisible split. `traceUniverse_card` gives at most $4(a+1)^a$ possible families. One family contains at most $4\cdot 2^a$ records. |
| [BagSelectTally](../MathProofs/HasseJump/BagSelectTally.lean) | `addMarks_eq` counts a marked set without double charging common names. `hits_join` applies this even when contacts first appear on different sides. |
| [BagSelectRules](../MathProofs/HasseJump/BagSelectRules.lean) | `legal_local` and `legal_join` localize the edge and colour restrictions and arbitrary prescribed bits. Positive requests on absent names fail. |
| [BagSelectState](../MathProofs/HasseJump/BagSelectState.lean) | `merge_summary` computes the exact summary of the union, keeping the first boundary. The full powerset definition of traces is evaluated only within one bag. |

### Counting and using the ranks

| Module | Result |
|---|---|
| [BagSelectMass](../MathProofs/HasseJump/BagSelectMass.lean) | `eval_collect` and `eval_combine` group equal keys, storing the resulting natural numbers. |
| [BagSelectCube](../MathProofs/HasseJump/BagSelectCube.lean) | `sum_cube` proves that matching pairs of local assignments count each global assignment once. |
| [BagSelectProduct](../MathProofs/HasseJump/BagSelectProduct.lean) | `Counts.attach` transfers arbitrary test sums. `Counts.mass` includes rejected assignments and gives $8^v$ for $v$ processed names. |
| [BagSelectSweep](../MathProofs/HasseJump/BagSelectSweep.lean) | `sweep_counts` and `sweep_full` start at each bag and attach both children, allowing repeated edges and different child bags. |
| [BagSelectPass](../MathProofs/HasseJump/BagSelectPass.lean) | `pass_eq` leaves the last two-counter test open. `ready_near_iff` identifies the conditioned reference triples. |
| [BagSelectIndex](../MathProofs/HasseJump/BagSelectIndex.lean) | `count_eq` adds disjoint charges. `count_weight` recovers the exact earlier weight and `count_bits` bounds every conditioned count by $4^{|U|}$. |
| [BagSelectUnrank](../MathProofs/HasseJump/BagSelectUnrank.lean) | `Index.inverse` uses two membership bits per name. `Index.unrank_none` handles invalid ranks. `Index.requests_spec` records up to $2n+1$ adaptive queries. |
| [BagSelectSupport](../MathProofs/HasseJump/BagSelectSupport.lean) | `sweep_packed` and `Counts.support` prove that stored rows have positive multiplicity, unique weights and realizing assignments. |
| [BagSelectCapacity](../MathProofs/HasseJump/BagSelectCapacity.lean) | `sweep_card` bounds the actual tables by a common alphabet, without enumerating the alphabet at run time. |
| [BagSelectWork](../MathProofs/HasseJump/BagSelectWork.lean) | `visits_le`, `queryVisits_le` and `rankVisits_le` charge the cubes and both unfiltered input products, including zero-answer passes. |
| [BagSelectIndexed](../MathProofs/HasseJump/BagSelectIndexed.lean) | In `Exact.Corridor`, `indexed_eq` and `indexed_spec` feed the projected directory to the existing recovery procedure. Successful guide search gives both optima. Failure rules out the specified layout promise. |

### Complementary targets

[BagProfileDual](../MathProofs/HasseJump/BagProfileDual.lean) treats one constant-mask group. In `Profile`, `spare_iff` characterizes feasible load sums by a single comparison and the capacity check on the first word. `Block.read_spare` reconstructs the joint bags with no enumeration of sum paths as input. In `Detour.Leaf`, `spare_rows` transfers every matching partial row, and `spare_reduce_rows` proves the entire complementary table invariant under shortening the first word.

**Scope.** The operation bounds leave the cost of arithmetic and table scans to the paper. The same guide may supply the blocks and the count, but large leaf bags can increase the runtime. The separate profile composition, the full two-side test and sharper bound under a condition on large intersections are written results. General guide composition in Lean, the arrow formulation, end-to-end time proofs and the unrestricted sharper bound remain open.

## Tranche 102

Start with [the small-bag reader](../../preprints/hasse-jump-treewidth/paper.pdf#page=228) for a leaf target or [the guide trial](../../preprints/hasse-jump-treewidth/paper.pdf#page=229) for both optima. The graph assumptions are symmetry and, for a supplied guide, linked occurrences, all names and edge coverage. Supplied maps may be wrong. They are checked before use. The graph-only algorithm also handles failure of the guide search.

### Prefix counts and output

In `Detour.Select`, growth finds distinct full components without enumerating paths. The screen produces its own reference weight on each prefix. In `Exact.Corridor`, a valid layout turns that screen into an exact solution.

| Module | Result |
|---|---|
| [BagSelectGrowth](../MathProofs/HasseJump/BagSelectGrowth.lean) | `mem_liveSide` restricts growth to the live set. `fullParts_eq` identifies the edge-contact test with the path specification. |
| [BagSelectPrefixOffers](../MathProofs/HasseJump/BagSelectPrefixOffers.lean) | `prefixOffers_mem` and `prefixOffers_card` choose the inside set first and spend the remaining budget on outsiders. At $k\le 3b$ only one small-set list is needed. |
| [BagSelectScreen](../MathProofs/HasseJump/BagSelectScreen.lean) | `screen_eq` and `screenWeight_eq` include overlapping blocks. `counted_iff_screenWeight` tests both membership and the total. `screen_length` uses the smaller of the offer bound and half the peak. `guidedScreen_spec` handles guide failure or both optima. |
| [BagSelectTriples](../MathProofs/HasseJump/BagSelectTriples.lean) | `triples_weight` counts ordered choices of two distinct full sides and `triples_project` recovers exactly the selected cuts. `triple_code` recovers the cut by intersection, proving `screenWeight_bits`. |

### Reading a row without the wide table

In `Detour.Leaf.Direction` a request may restrict the root by an arbitrary Boolean predicate. It specifies the desired union before any tree is unfolded. The full receipt contains the expansion, the retained tree and the tree with all hidden pieces attached.

| Module | Result |
|---|---|
| [BagLeafStitch](../MathProofs/HasseJump/BagLeafStitch.lean) | `stitch_spec` folds the chosen components against one tip. Each exposed child has fewer forks than the size of its component. |
| [BagLeafReadPieces](../MathProofs/HasseJump/BagLeafReadPieces.lean) | `readLayer_spec` keeps the decision keys and reads the first exposing child on the previous layer. `assembleRow_spec` charges each name off the root at most once. |
| [BagLeafSmallRoot](../MathProofs/HasseJump/BagLeafSmallRoot.lean) | `reader_sound` gives the unrestricted decision and witness. `smallRoot_iff` and `smallRoot_result` handle a required interface, with a fork bound for the actual root. |
| [BagLeafTrim](../MathProofs/HasseJump/BagLeafTrim.lean) | In `Leaf`, `Receipt.Good.trim` intersects both trees with the forced union. Expansion, grafts and fork counts survive. |
| [BagLeafRestore](../MathProofs/HasseJump/BagLeafRestore.lean) | `restore_spec` restores an optional union with at most one new hidden attachment. `Sized` tracks the retained and full fork counts separately. |
| [BagLeafReadStep](../MathProofs/HasseJump/BagLeafReadStep.lean) | `readSide_spec` finds the child receipt by its bag. `selectPair_spec` chooses compatible predecessors and `readStep_spec` proves the joined and trimmed row. |
| [BagLeafReadScan](../MathProofs/HasseJump/BagLeafReadScan.lean) | `readRounds_spec` retains earlier receipts and treats a repetition as a join with padding. `readScan_spec` permits the full repetition budget at each original fork. |
| [BagLeafSmallWitness](../MathProofs/HasseJump/BagLeafSmallWitness.lean) | `smallAt_iff` covers partial rows and `smallAt_result` a complete prescribed root. `smallWitness_iff` and `smallWitness_some` select any feasible root and bound the whole output. |

For $u$ names, $a$ names outside the boundary and $h$ original forks, at most $r=h((a+1)^{k+1}+1)$ forks survive in the retained tree. There are at most $r(2u+3)+u+1$ in the full tree. Trimming can leave an empty bag, so keeping its position matters.

### Completing intersections and assembling the local trees

In `Detour.Leaf` the target is $F$, the original graph with just the parent–child intersections made cliques. A different local tree can replace each fork as well as each tip.

| Module | Result |
|---|---|
| [BagLeafAdhesionHost](../MathProofs/HasseJump/BagLeafAdhesionHost.lean) | `PairwiseHosted.host` gives a common host, also for local trees spanning only a subset of the names. |
| [BagLeafAdhesionSplice](../MathProofs/HasseJump/BagLeafAdhesionSplice.lean) | `spliceAt_spec` attaches a child at the first host, preserving the root bag and taking the union of the two bag families. |
| [BagLeafAdhesion](../MathProofs/HasseJump/BagLeafAdhesion.lean) | `covers_fillAdhesions` preserves guide coverage. `complete_adhesions` makes every required interface a clique. `Glued` records what assembly preserves. |
| [BagLeafAdhesionGlue](../MathProofs/HasseJump/BagLeafAdhesionGlue.lean) | `Glued.fork` inserts the two children independently, even at different hosts. |
| [BagLeafAdhesionWidths](../MathProofs/HasseJump/BagLeafAdhesionWidths.lean) | `localPiece_of_width` reroots at the incoming interface. `fillAdhesions_width` equates global feasibility on $F$ with all local width tests. |
| [BagLeafAdhesionComplete](../MathProofs/HasseJump/BagLeafAdhesionComplete.lean) | `stitchGuide_iff` and `stitchGuide_some` give exact recovery on $F$. `stitchGuide_cliques` handles original clique adhesions. |
| [BagLeafAdhesionSize](../MathProofs/HasseJump/BagLeafAdhesionSize.lean) | `new_names` pays for each local fork at a highest occurrence. `stitchGuide_forks` adds two attachments per original fork. |
| [BagLeafAdhesionContract](../MathProofs/HasseJump/BagLeafAdhesionContract.lean) | `collapseBags_linked` maps the original bags through connected fibres. `restore_isolates` reinstates missing names. |
| [BagLeafAdhesionMinor](../MathProofs/HasseJump/BagLeafAdhesionMinor.lean) | `checkMinor_iff` checks connectivity and lifts of all required edges. `stitchGuide_checked` permits a different map for each bag. |

### Exact search including uncertified failures

The `Leaf.Improve` modules use a width-dependent supergraph only as the source of local minor models. The guide still covers the original graph and the local targets still come from $F$.

| Module | Result |
|---|---|
| [BagLeafForcedPair](../MathProofs/HasseJump/BagLeafForcedPair.lean) | `forcedPair_host` turns absence of a common bag into an affordable split cut. `trial_cost` charges the actual residual search. |
| [BagLeafPairCut](../MathProofs/HasseJump/BagLeafPairCut.lean) | `Gap.blocks` and `gap_of_false` identify the affordable shores, allowing unused output ports. |
| [BagLeafImprove](../MathProofs/HasseJump/BagLeafImprove.lean) | `Gap.preserve` keeps every affordable shore. `improve_stable` proves one round suffices. `improve_width` preserves feasibility at this budget. `all_trials_cost` sums the residual charges. |
| [BagLeafCertified](../MathProofs/HasseJump/BagLeafCertified.lean) | `checked_iff` uses all the maps. `obstruction_sound` needs only one passing map for a failing bag. `obstruction_of_checked` finds such a bag on a fully certified failure. |
| [BagLeafAdaptive](../MathProofs/HasseJump/BagLeafAdaptive.lean) | `adaptive_iff` uses the whole graph only on unresolved failure. `search_iff` and `search_some` include guide construction, greedy proposals and a single-bag default. |
| [BagLeafThreshold](../MathProofs/HasseJump/BagLeafThreshold.lean) | `improve_antitone` and `checkAt_down` transfer a fixed certificate to every lower budget. `local_through` proves agreement with local assembly throughout that range. |
| [BagLeafOutput](../MathProofs/HasseJump/BagLeafOutput.lean) | In `Exact.Corridor`, `firstTree_eq` keeps the first successful tree. `treeRows_length` and `treeRows_cover` bound and justify the directory of its bag subsets. `treeRows_both` uses the existing report. |
| [BagLeafJoint](../MathProofs/HasseJump/BagLeafJoint.lean) | `firstGuide_spec` gives the optimum width, the returned tree and its size. `viaGuide_both` permits arbitrary proposed maps. `automaticGuide_both` proves both optima and tape length $2n+1$ from the order and two search parameters. |

**Limits.** The Lean report uses `jumpResult` separately for the list. The [written bound](../../preprints/hasse-jump-treewidth/paper.pdf#page=231) uses tape-based list recovery, supplied maps passing at the optimum and polynomially bounded guide size. The [one-bag variant](../../preprints/hasse-jump-treewidth/paper.pdf#page=231) constructs its own maps at the preceding width. That search is a written result with a Python replay. The automatic Lean procedure can require a whole-graph fallback. Unrestricted profile composition, fast partition counting and unranking, complete machine-time bounds and the unrestricted sharper simultaneous bound remain open here. See the [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-102-replays) and [checks](../../VERIFY-196.md#tranche-102-checks).

## Tranche 101

The [leaf search](../../preprints/hasse-jump-treewidth/paper.pdf#page=222) now returns the expanded target, the retained bags and the full tree. There are two ways to compute the accepted keys. The first keeps all partial unions and supports backtracking. The second stores one message per attainable bag and tests omitted components separately. The two return the same set of roots at each target. All declarations below are in `HasseJump.Frontier.Detour.Leaf`, with the last eight modules in its `Direction` namespace.

### Witnesses for the direct test

| Module | Result |
|---|---|
| [BagLeafTrace](../MathProofs/HasseJump/BagLeafTrace.lean) | `Book.Records` requires the original keys and a correct reader on every key. `Book.back_spec` selects a compatible pair by first minimizing the left key among those with a partner, then the right key. |
| [BagLeafBranches](../MathProofs/HasseJump/BagLeafBranches.lean) | `Book.Records.pair` lifts a row transition. `branches_spec` reconstructs a small valid tree at every unrestricted row. |
| [BagLeafSize](../MathProofs/HasseJump/BagLeafSize.lean) | `fork_charge` bounds the sum of the child weights by the parent weight. `branch_cost` bounds the unfolded fork count at round $j$ by $j$ times the number of names off the root. `branches_cost` gives $3^{\lvert U\rvert}\lvert U\rvert$ for the final table. |
| [BagLeafRecover](../MathProofs/HasseJump/BagLeafRecover.lean) | `outputBags_hidden` characterizes the union of all roots without enumerating profiles. `recoverAt_some` and `recoverAt_exists` handle a required subset of the root. |
| [BagLeafReceipt](../MathProofs/HasseJump/BagLeafReceipt.lean) | `Receipt.Good` checks expansion, fit, grafts, validity and the key. `add_spec` checks the duplicate left root and the right boundary. `merge_spec` handles both a first fork and an extra copy. |
| [BagLeafWitness](../MathProofs/HasseJump/BagLeafWitness.lean) | `witnesses_spec` proves the invariant on every partial row. `witnessAt_iff` and `witnessAt_some` give success and the realized trees for a specified root. `witness_none` and `witness_some` cover free root selection. |

### Guide substitution

| Module | Result |
|---|---|
| [BagLeafGuideProject](../MathProofs/HasseJump/BagLeafGuideProject.lean) | `project_from_bag` reroots a global tree at a host of the parent bag, then intersects all bags with one leaf. |
| [BagLeafGuide](../MathProofs/HasseJump/BagLeafGuide.lean) | `fixForks` replaces each tip by a local tree with the parent intersection at its root. `fixForks_preserves` tracks edges witnessed in a subtree, including when the subtree alone does not cover the whole induced graph. |
| [BagLeafGuideComplete](../MathProofs/HasseJump/BagLeafGuideComplete.lean) | `fixForks_iff` gives exact width decision on the graph completed on every fork of a linked covering guide spanning all names. `fixForks_cliques` gives the original graph when the fork bags are cliques. The path in [Lemma 16.6 and its discussion](../../preprints/hasse-jump-treewidth/paper.pdf#page=222) explains the restriction. |

### Directional leaf computation

| Module | Result |
|---|---|
| [BagLeafClip](../MathProofs/HasseJump/BagLeafClip.lean) | `Valid.clip` preserves coverage when the retained names are closed off the root. `Fixed.clip` preserves fits when the restriction keeps all boundary names present. |
| [BagLeafSpread](../MathProofs/HasseJump/BagLeafSpread.lean) | `forced` uses bounded graph growth. `clip_child` restricts a child to the least possible union closed off its parent and containing the forced set. |
| [BagLeafMessage](../MathProofs/HasseJump/BagLeafMessage.lean) | `messages_unique` and `messages_card` give one message per attainable bag and at most $(\lvert U\setminus A\rvert+1)^{k+1}$ in total. `target_messages` restores any partial row. `child_messages` handles a prescribed ceiling on the union. |
| [BagLeafSide](../MathProofs/HasseJump/BagLeafSide.lean) | `Correct` specifies exactly the unrestricted row query. `side_complete` shows that a successful child can send a smaller union. `offers_eq` generates just the private choices needed. |
| [BagLeafTransition](../MathProofs/HasseJump/BagLeafTransition.lean) | `step_sound` and `step_complete` prove the parent test. Both child unions can shrink without introducing an overlap off the parent. `mount_origin` removes trailing grafts from the projection. |
| [BagLeafDirections](../MathProofs/HasseJump/BagLeafDirections.lean) | `scan_eq` proves the direct scan computes exactly the projected messages, including positive repetitions under the smaller budget. `solve_eq` gives all roots with any correct query. |
| [BagLeafDirectory](../MathProofs/HasseJump/BagLeafDirectory.lean) | `directory_card` and `layer_card` bound the number of bag and component pairs by $\lvert U\rvert(\lvert U\rvert+1)^{k+1}$. Each layer reads only its predecessor. |
| [BagLeafExpose](../MathProofs/HasseJump/BagLeafExpose.lean) | `expose` descends to the first bag touching a component and retains the edge conditions at the original root through every skipped bag. |
| [BagLeafPieces](../MathProofs/HasseJump/BagLeafPieces.lean) | `pieces_iff` reduces an arbitrary query to one query per residual component present, requiring the whole component and rejecting a partial intersection. |
| [BagLeafOracle](../MathProofs/HasseJump/BagLeafOracle.lean) | `query_complete` pays one layer for each remaining name off the root. `oracle_correct` and `directional_eq` remove the query hypothesis using $\lvert U\rvert$ layers. |
| [BagLeafFast](../MathProofs/HasseJump/BagLeafFast.lean) | `profiles_eq` shares the component directory across the full catalogue. `allRoots_eq` and `allRoots_width` bypass target enumeration for the root projection and whole-graph decision. `directional_witness` connects a reported root to the direct reader. |

**Limits.** This is a component-based directional test. The original arrow formulation has a separate written proof. The direct reader still uses wide tables. The fixed-fork construction does not implement general profile operations. The weighted prefix count, end-to-end time bounds and unrestricted sharper simultaneous bound remain incomplete. See the [checks](../../VERIFY-196.md#tranche-101-checks).

## Tranche 100

**The leaf catalogue in Section 16.3.** For a symmetric Boolean graph on numbered names, a vertex set $U$, a boundary $A\subseteq U$ and a width $k$, the [catalogue](../MathProofs/HasseJump/BagLeafCatalogue.lean) computes accepted pairs of a pruned shape and a typical target. The [root projection](../MathProofs/HasseJump/BagLeafComplete.lean) recovers exactly the bags that can root a linked binary decomposition on $U$ at that width. For the whole graph and every boundary, `leafTest_width` identifies nonemptiness with `TreewidthLE` in the original forest model.

The following results are in `HasseJump.Frontier.Detour.Leaf`. The [direct test](../../preprints/hasse-jump-treewidth/paper.tex) uses $U$ throughout, including the vertices that only occur in hidden branches. Thus hidden components and both clique completions need no separate inputs. The proof reuses the [partial edge invariant](../MathProofs/HasseJump/BagLeafTable.lean) and [finite iteration](../MathProofs/HasseJump/BagLeafRepeat.lean).

| Module | Result |
|---|---|
| [BagLeafHidden](../MathProofs/HasseJump/BagLeafHidden.lean) | `mem_hidden` characterizes all unrestricted partial trees by closing the small tips under binary joins. `valid_card` bounds the union of rows from arbitrary shapes by $3^{\lvert U\rvert}$. |
| [BagLeafMount](../MathProofs/HasseJump/BagLeafMount.lean) | `HasTrees.hang` builds witnesses when attaching a branch at a duplicate of the current root. `mount_add` proves closure under another attachment. |
| [BagLeafFixed](../MathProofs/HasseJump/BagLeafFixed.lean) | `mem_fixedRows` gives the exact states of a fixed expansion, including any number of hidden branches at any position. |
| [BagLeafExpand](../MathProofs/HasseJump/BagLeafExpand.lean) | `mem_fullRows` includes all positive repetitions of nonterminal loads. Even the empty padding child can have boundary-free hidden branches. |
| [BagLeafDecision](../MathProofs/HasseJump/BagLeafDecision.lean) | `fixed_iff` separates the retained tree from its grafts. `Grafts.boundary` and `Grafts.root` preserve boundary names and the root bag. `passes_iff` characterizes success, and `passes_decomposition` gives an actual forest witness on the whole graph. |
| [BagLeafMove](../MathProofs/HasseJump/BagLeafMove.lean) | `absorb` advances the actual word alone. `duplicate` advances the target alone, preserving both row coordinates. |
| [BagLeafCompare](../MathProofs/HasseJump/BagLeafCompare.lean) | `actual` reads exact masks and loads. `roots_compare` characterizes a prescribed root using comparison of actual loads with the proposal, with no expansion in the statement. |
| [BagLeafSegment](../MathProofs/HasseJump/BagLeafSegment.lean) | `segment_le` lifts the existing grid order `Profile.Below` on nonempty words. `segment_rows` proves equality of the entire table under shortening, before filtering on total coverage. |
| [BagLeafWords](../MathProofs/HasseJump/BagLeafWords.lean) | `mem_words` generates exactly the nonempty typical words within capacity by extending suffixes. `stage_card` bounds nonempty survivors by $(c+1)4^{c+1}$ for maximum load $c$. |
| [BagLeafShape](../MathProofs/HasseJump/BagLeafShape.lean) | `mem_accepted` gives the witness invariant. `Labels.recover` gives a generated target below the supplied loads with the same possible root bags. |
| [BagLeafBudget](../MathProofs/HasseJump/BagLeafBudget.lean) | `Shape.groups_budget` proves the cutoff $\max(1,a)(2a+1)$ for $a=\lvert A\rvert$. Twice the subtree union size minus the mask size decreases along every genuine child edge. |
| [BagLeafCatalogue](../MathProofs/HasseJump/BagLeafCatalogue.lean) | `Shape.mem_shapes` proves exact enumeration by splitting the budget. `catalogue_sound` and `catalogue_complete` include the shape conditions and both profile guarantees. |
| [BagLeafPrune](../MathProofs/HasseJump/BagLeafPrune.lean) | `prune_tip` and `prune_one` move branches with no new boundary name off the retained tree, preserving the row. |
| [BagLeafGroup](../MathProofs/HasseJump/BagLeafGroup.lean) | `group_one` merges a sole surviving child of unchanged mask. Freshness forces that child to have a nonterminal group. |
| [BagLeafNormalize](../MathProofs/HasseJump/BagLeafNormalize.lean) | `normalize` works upwards from every width-bounded valid partial tree to a pruned shape and loads realizing its row. |
| [BagLeafComplete](../MathProofs/HasseJump/BagLeafComplete.lean) | `root_of_candidate` preserves a candidate's root through pruning and shortening. `mem_outputBags`, `leafTest_iff` and `leafTest_width` close the decision argument. |

**Scope.** The catalogue and root sets are executable. The reconstruction of a realizing tree is existential. This proof covers the first leaf decision by a direct table. The separate directional algorithm, witness backtracking, composition through arbitrary guides, fast weighted prefix totals and the full machine-time bounds still need work. See the [checks](../../VERIFY-196.md#tranche-100-checks) and [finite comparisons](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-100-replays).

## Tranche 99

**Global linked decomposition, Section 16.1.** Let $G$ be a symmetric Boolean graph on `Fin n`, and let $H$ be the relation it represents. At every feasible width $k$, `Select.Fatness.linked_decomposition` produces a `Decomposition H k` all of whose bags satisfy `OpenLinked G`. For every cut covered by $X$, the smaller number of bag members on the two open sides is at most the number of members of $X$ outside the bag. Taking $k$ to be the treewidth gives the optimal witness used by the selective search. The argument uses no layout hypothesis.

| Module under [HasseJump](../MathProofs/HasseJump.lean) | Role in the proof |
|---|---|
| [BagSelectFromSchedule](../MathProofs/HasseJump/BagSelectFromSchedule.lean) | `from_treewidth` reads the exact schedule as a binary tree. The region conditions give connected occurrences, full coverage and a bag bound of $k+1$. |
| [BagSelectLex](../MathProofs/HasseJump/BagSelectLex.lean) | `minimal_counts` minimizes one natural number at a time, from size $n$ through zero. The family of feasible trees can be infinite. |
| [BagSelectReroot](../MathProofs/HasseJump/BagSelectReroot.lean) | `expose` moves the cut from an empty exterior tip to an occurrence of the offending bag $W$. `reroot` inserts a fork carrying $W$, keeping its old occurrence as one child. The two children together preserve every positive size count. |
| [BagSelectToForest](../MathProofs/HasseJump/BagSelectToForest.lean) | `GuideTree.positions` distinguishes occurrences even at equal bags. `decomposition` uses reverse prefix order on addresses and takes the highest occurrence of each name as its home. |
| [BagSelectPositions](../MathProofs/HasseJump/BagSelectPositions.lean) | `below_tally` and `copy_tally` match counts strictly below a fork with sums over the same addresses in the two copies. |
| [BagSelectGlobal](../MathProofs/HasseJump/BagSelectGlobal.lean) | `copy_child_le` transfers both strict decreases to the original occurrence of $W$. `improve` uses the [root split](../MathProofs/HasseJump/BagSelectRoot.lean) and compares with the tree before rerooting. `all_openLinked` rules out a failing bag at a minimum. `linked_decomposition` returns to the original representation. |

The starting bound matters. In $K_{b,2b-1}$ with $b\ge2$, putting the larger part and one varying member of the smaller part in each bag of a path passes every open-side test at width $2b-1$. Swapping the two parts gives width $b$. The argument for optimality starts with a feasible optimum.

**Recovery and counting, Sections 16.1 and 16.2.** The following search results are in `Frontier.Exact.Corridor`. `Both` requires the witness check, simultaneous minimality against every passing solution and a decomposition tape of exactly $2n+1$ records.

| Module | Guarantee |
|---|---|
| [BagSelectCertified](../MathProofs/HasseJump/BagSelectCertified.lean) | `linked_compatible` discharges the extra compatibility assumption. For a layout and a permutation of the names, `layout_decides` decides each budget and `layout_both` proves exact recovery. `common_both` allows the intersection with any finite family of other valid layouts. `counted_both` still requires a count certificate along the prefixes at the optimum. |
| [BagSelectToBlocks](../MathProofs/HasseJump/BagSelectToBlocks.lean) | `GuideTree.Usable.blocks` computes the blocks from the guide and $p\ge1$. There are at most $\max(n,1)$ disjoint blocks, of size at most $p$, with crossing cover budget $5t+1$. The empty graph uses one empty block. |
| [BagSelectGuided](../MathProofs/HasseJump/BagSelectGuided.lean) | `guide_decides` includes a proposal table length bound. With $p>0$, `guided_spec` proves `Both` on success and excludes a layout with budgets $t,p$ on failure. `guided_complete` gives success under that promise. `guidedTotal P t p` tries $p+1$ and uses `fromNets` on failure. `guidedTotal_both` has no layout premise. |
| [BagSelectForget](../MathProofs/HasseJump/BagSelectForget.lean) | In `Detour.Select`, `counters_correct` gives $|S|$ and $|S\setminus C|$ by counting each name where it leaves the tree towards the root. `extra_states` bounds the second coordinate by $k+1$ possibilities for $|S|\le k$. `total_counters` splits the reference total for disjoint blocks and still ranges over the wide family. |

**Retained positions, Section 16.3.** In `Frontier.Detour.Leaf` the input consists of the required symmetric graph, retained names $Z$, boundary, width, and a binary tree of masks and load bounds.

- [BagLeafTable](../MathProofs/HasseJump/BagLeafTable.lean) proves the subtree invariant in `mem_table`. A row records the root bag and all names below or at it. An edge incident with a name private to that subtree must already be covered there. `accepts_iff` characterizes realizability on the supplied positions and `table_card` bounds the number of rows by $3^{|Z|}$.
- [BagLeafRepeat](../MathProofs/HasseJump/BagLeafRepeat.lean) allows every positive repetition of each nonterminal entry with an empty padding tip for unary steps. `Sound.card` bounds the union over all expansions. `rounds_closed` gives closure after $3^{|Z|}$ rounds. `expanded_sound` and `Expansion.complete` prove the two directions of `feasible_iff`. Terminal entries remain single.

**Scope.** The proof of linked existence does not implement a fast search for a minimizer. The explicit proposals still include a factor $(n+1)^{3(5t+1)}$. Choosing retained names, certifying and attaching hidden pieces, generating targets and proving the alternative directional leaf test remain to be done. Fast weighted counting, the full machine-time estimates and the unrestricted sharper simultaneous bound remain open. See the [finite tests](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-99-replays) and [verification record](../../VERIFY-196.md#tranche-99-checks).

## Tranche 98

**PARTIAL.** See the [build and verification record](../../VERIFY-196.md#tranche-98-checks) and [three finite replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-98-replays). All fifteen modules are under `HasseJump.Frontier.Detour`. The first eleven use `Guide`, including the generic network routines in `Guide.Flow`. The final four use `Select.Fatness`.

### From a residual list to a minimum vertex cut

| Module | Result |
|---|---|
| [BagGuideResidual](../MathProofs/HasseJump/BagGuideResidual.lean) | `scan_spec` accounts for removing just one crossing entry on every shore. Distinct copies of the same directed edge and entries in opposite directions are allowed. |
| [BagGuideAugment](../MathProofs/HasseJump/BagGuideAugment.lean) | `walk_spec` returns a closed set missing the sink or an updated list of equal length with a pending path starting in the original reached set. `restore_valid` telescopes the change in the outgoing count on every shore. The cost is the sum of entries inspected and discoveries unwound. |
| [BagGuideFlow](../MathProofs/HasseJump/BagGuideFlow.lean) | `run_spec` at threshold $b+1$ returns a minimum source shore of capacity $j\le b$ after $j+1$ searches or excludes all such shores after $b+1$ augmentations. `run_cost` bounds the charge by $(b+1)(N-1)(m+1)$ for $N$ ports and $m$ unit arcs. |
| [BagGuideNetwork](../MathProofs/HasseJump/BagGuideNetwork.lean) | `network_length` bounds the split list by $M=(3n+n^2)(t+1)+n$. All ports are retained, including isolated ones. `network_shore` decodes an affordable shore and `Shore.network_cut` encodes a feasible pair. In each direction the charge is exact. |
| [BagGuideQuery](../MathProofs/HasseJump/BagGuideQuery.lean) | `flowExtra_spec` minimizes the extra deletion for one admissible colouring. `flowSets_subset` and `flowSets_iff` give inclusion in the reference enumeration and equivalence on nonemptiness for marks in the region. `arcWork_le` prices the inspections and unwinds over all queries. |

### Executable recursion

| Module | Result |
|---|---|
| [BagGuideGrow](../MathProofs/HasseJump/BagGuideGrow.lean) | `growFrom_spec` gives precisely the smaller of $p+1$ and the component size after $p$ steps from an undeleted vertex. At $n$ steps the whole component is obtained. `growFind_grows` instantiates the deletion tree for symmetric graphs and $p\ge1$, including an empty set of branches as a dead end. |
| [BagGuideOrder](../MathProofs/HasseJump/BagGuideOrder.lean) | `padMarks_spec` takes the least unused names. `parts_eq` and `parts_nodup` give each component once. `pickPair` uses sorted lists as a lexicographic key. |
| [BagGuideChoose](../MathProofs/HasseJump/BagGuideChoose.lean) | `chooseSplit_none` characterizes failure of both tests. `chooseSplit_ok` bounds the actual deletion and every residual component using its paired protected guess. `SplitOK.child` proves child boundary and strict size bounds. |
| [BagGuideAssemble](../MathProofs/HasseJump/BagGuideAssemble.lean) | `assemble_spec` covers all edges and links every occurrence along a spine with one child per component in the supplied order. |
| [BagGuideBuild](../MathProofs/HasseJump/BagGuideBuild.lean) | `gather` propagates child failure. `buildGuide_spec` holds with more levels than names in the current region. With $n+1$ levels, `guide_spec` takes only a symmetric graph and $t,p$ with $p\ge1$. Failure excludes every promised layout. Success yields a usable tree on all names, even if no promised layout exists. No confinement hypothesis is required. |
| [BagGuideAccount](../MathProofs/HasseJump/BagGuideAccount.lean) | `charge_root` bounds assignments, generated arcs, inspections, unwinds and deletion-tree nodes by $n$ times `splitLimit`. It includes siblings after failures and the second forest on first-test success. `interiors_le` accounts for the disjoint child interiors. Set manipulation, sorting, component growth and assembly still need a machine cost. |

With $M=(3n+n^2)(t+1)+n$ and $R=(2n+1)(M+1)$, the bound for these operations is

$$
n\left(3^{4t+1}\bigl(1+M+(t+1)R\bigr)+2^{4t+1}(t+1)(p+1)^t\right).
$$

The [audit](../HasseJumpAudit.lean) combines `guide_spec` and [GuideTree.Usable.layout](../MathProofs/HasseJump/BagGuideLayout.lean). Each returned guide gives a layout with cover budget $5t+1$ and the original block budget $p$. An input layout at budget $t$ with blocks of size at most $p$ forces success. The executable tests cover both outcomes of the residual search, a protected component at its size threshold, rejection and a successful first split on a star.

### A separation at a deficient root

[BagSelectMinimum](../MathProofs/HasseJump/BagSelectMinimum.lean) takes all open-side terminals of a failed inequality. `minimum_of_not_openLinked` minimizes the separator with the common names forced and establishes both strict terminal bounds. [BagSelectExchange](../MathProofs/HasseJump/BagSelectExchange.lean) supplies the local inequalities without a disjoint-path witness. Removing the additions from the separator and moving the region below the bag across the cut costs at most the open side of the bag. Reversing the cut gives the other bound. `Minimum.bounds` and `Minimum.root` connect this to the numerical comparisons of tranche 97.

[BagSelectCopies](../MathProofs/HasseJump/BagSelectCopies.lean) restricts the original tree to each side and extends every separator occurrence to the copy root. `joined_spec` gives coverage and connected occurrences after joining to a separator bag. [BagSelectRoot](../MathProofs/HasseJump/BagSelectRoot.lean) supplies the region at every position by `below_root`. The theorem `split_root` constructs the joined tree, shrinks both root copies strictly and gives the size and tie comparisons for every old position.

**Remaining work.** The root step does not yet establish the simultaneous property at every bag of some optimum. Rerooting with the appropriate occurrence counts and the choice of a globally minimal profile remain to be formalized. The adjacency-list time bound, complete leaf procedures of Section 16.3, fast weighted counts and end-to-end time bounds are also outstanding. The unrestricted sharper simultaneous bound remains open.

## Tranche 97

**PARTIAL.** The [checks and audit](../../VERIFY-196.md#tranche-97-checks) distinguish the earlier guide checkpoint and the resumed work. The [replays](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-97-replays) give separate finite comparisons.

### Recovering the guide and the layout

The notation below is in `HasseJump.Frontier.Detour.Guide`. A [call](../MathProofs/HasseJump/BagGuideCalls.lean) records a successful test, $S\subseteq U$ and $|S|\le t$. The test proposition alone does not identify the recorded $S$. The new hypothesis `Call.Confined` requires every omitted residual component to lie in $U$ and have size at most $p$, recursively. In [BagGuideSearch](../MathProofs/HasseJump/BagGuideSearch.lean), `Call.exists_confined` obtains this stronger certificate from a layout.

[BagGuideTree](../MathProofs/HasseJump/BagGuideTree.lean) indexes bags by Boolean paths. `GuideTree.Linked` requires the parent and child to share through the child root, and two children to share through the parent. `linked_connected` and `highest` give connected occurrences and a highest occurrence. `Usable` requires edge coverage, linking, an ordinary root, and bags of size at most $5t+1$ except for leaves with at most $p$ names outside the parent.

In [BagGuideRecover](../MathProofs/HasseJump/BagGuideRecover.lean), `Call.recover` yields a usable guide with names $U$ and $B\cap U$ in the root for a symmetric graph. `exists_spine` chains copies of the bag $W\cup S$. Each component $D$ contributes either a recursive guide or a leaf on $D\cup S$. Distinct components are disjoint and an edge avoiding $S$ stays within a component. `GuideTree.exists_of_layout` composes the existence proofs using choice.

[BagGuideLayout](../MathProofs/HasseJump/BagGuideLayout.lean) proves the converse with cover budget $5t+1$ for $p\ge1$. `Inside.child` keeps the covering bag for an edge incident with a private name inside that child's subtree. `Inside.guard` gives its crossing cover. `Packs.join` suppresses empty regions. `GuideTree.Usable.packs` gives a tree with disjoint siblings and nonempty blocks when there are names, and `Usable.layout` permits a single empty leaf for the empty graph. The distinction matters because `Select.Layout` alone allows overlapping children.

### Searching the two tests

[BagGuideFirst](../MathProofs/HasseJump/BagGuideFirst.lean) represents the three classes by $(Z,A)$ with $Z\subseteq W$ and $A\subseteq W\setminus Z$. The second side is the remainder. `card_colours` counts $3^{|W|}$ choices. `First.normal` removes deleted marks and names outside $U$ from the extra cut. It uses `Link.induced_interior` to retain separation. `card_extras` counts the subsets up to the remaining budget by binomial coefficients. `mem_cutList` uses the existing `linkBit` test. The executable `firstSets` returns deletions, and `firstSets_iff` characterizes nonemptiness.

[BagGuideSplit](../MathProofs/HasseJump/BagGuideSplit.lean) encodes an affordable split-network cut by the input and output copies on its source side. `Shore.cut` uses the output side's crossing cover. `Cuts.shore` constructs a shore from reachable outputs and the additional cut, recovering the exact additional cut by subtraction. `first_iff_shore` assumes $W\subseteq U$.

[BagGuideWork](../MathProofs/HasseJump/BagGuideWork.lean) sums the second search over all subsets of $2t+1$ marks. `secondSets_iff` assumes a finder satisfying `Grows` for every guess. `sets_of_layout` proves one enumeration succeeds. `firstSets_budget` and `secondSets_budget` apply to the sets returned. `Call.work_root` bounds first-test allowances plus second-test visits by $n(3^{4t+1}(t+1)+2^{4t+1}(t+1)(p+1)^t)$ for $p>0$ on a symmetric graph. The first term budgets $t-|Z|+1$ residual searches per admissible guess. The second uses the choice-based `deleteFind`. This does not price a Lean implementation of flow or give this bound for exhaustive cut enumeration.

### Selection and the profile of bag sizes

[BagGuideSelect](../MathProofs/HasseJump/BagGuideSelect.lean) derives `Select.Linked` from the open-side separation inequality by restoring the bag names on the separator. `Tree.Proper.apart` proves pairwise disjointness of the block family. `Call.selection` gives one family for both the layout descent and the split weighted total on every prefix.

[BagSelectFatness](../MathProofs/HasseJump/BagSelectFatness.lean) counts occurrences, including repeated bags. `Bounds.sizes` shows that whenever one copy keeps the original size the other falls below the old root size. `root_shrinks` and `split_profile` isolate the root inequalities and the strict lexicographic decrease. The latter takes the largest original size at least the root size for which both copies shrink.

**Remaining work.** The disjoint paths and modified decompositions supplying those size hypotheses, a verified implementation and cost of flow, complete leaf algorithms, fast weighted counts and end-to-end time bounds remain open in Lean. The unrestricted sharper simultaneous bound remains open.

## Tranche 96

**Lean verified on nibbles; kernel replay passed.** The five new modules below compiled afresh with Lean 4.35.0 at `-M24576` with warnings as errors, and the changed umbrella and the full audit compiled afresh. The kernel then replayed every object of the library, the companion modules and the three audit roots over the imported external base, which the fresh replay of tranche 95 checked. The [checks](../../VERIFY-196.md#tranche-96-checks) give the logs and the limits. The unrestricted sharper bound remains open.

### The guide search, its tests, its budget and its calls

[Section 16.2](../../preprints/hasse-jump-treewidth/paper.pdf#page=211) gives the guide search: pad the boundary to $4t+1$ marks, find a set of at most $t$ names by one of two tests, and recurse on the residual components. The five modules use `HasseJump.Frontier.Detour.Guide`.

| Module | Scope |
|---|---|
| [BagGuideTests](../MathProofs/HasseJump/BagGuideTests.lean) | `First` is the first test: the marks split into deleted names and two sides of at most $3t$ marks each, and a cut off both sides, of size at most $t$ together with the deleted names, keeps the sides apart in the residual graph. `Second` is the second test: $2t+1$ protected marks and a set of at most $t$ names off them whose residual component at every protected mark has at most $p$ vertices. Both are stated for a graph. `first_of_cover` shows that the crossing cover of a region with at most $3t$ marks inside and outside passes the first test with its own marks deleted, `Guards.confine` that a cover keeps the residual components of its region inside it, and `leaf_tests` that at a leaf the marks off the cover either fit in one side of the first test or leave $2t+1$ protected marks for the second. `Realizes.node` and `Realizes.parent_thin` locate the thin sides of a layout tree, and `Layout.tests` shows that a layout with blocks of at most $p$ vertices makes one of the two tests succeed in the induced graph. |
| [BagGuideDelete](../MathProofs/HasseJump/BagGuideDelete.lean) | The deletion tree of the second test. `Grown` is a set reached from its mark through itself, `Grown.step` adds one vertex of the residual component along an edge, `Grown.exists` grows $p+1$ vertices when the component has more than $p$, and `Grown.spread` turns a grown set with two members into a spread set. `Grows` specifies a finder that reports the unprotected part of such a set at a protected mark with too large a component and reports something whenever there is one; `deleteFind` is one. `Grows.sound` shows that every set returned from a start avoiding the marks is a solution, `Grows.complete` that every solution of size at most the budget covers a returned one, `Grows.visits` bounds the visited nodes by $(t+1)(p+1)^t$ and `Grows.card_search` the returned sets by $(p+1)^t$, and `Solution.zero` that at $p=0$ a solution protects no mark. |
| [BagGuideBudget](../MathProofs/HasseJump/BagGuideBudget.lean) | `sideOf.link` links two distinct names of one residual component and `sideOf.same` identifies the component from each of its names; `sideOf_induced_subset` keeps the components of a name inside the induced set. `First.set_budget` bounds the marks of every residual component of a successful first test by $3t$ and `Solution.set_budget` bounds the components at the protected marks of a solution by $p$ vertices and the others by $2t$ marks. `bag_size` gives the bag of at most $5t+1$ names, `First.child` the child boundaries of at most $4t$ names, `Second.child` the private components and the boundaries of at most $3t$ names off the marks, and `tests_budget` the common statement. |
| [BagGuideCalls](../MathProofs/HasseJump/BagGuideCalls.lean) | `Guards.restrict`, `Thin.restrict` and `Layout.restrict` show that cutting the blocks of a layout down to a subset keeps every cover, so the layout promise passes to induced subgraphs. `Call` is a call of the search on a current set with a boundary: a single bag, or a successful test whose residual components with boundaries of at most $4t$ names are the children in the induced graphs. `Call.bound` shows that a tree on $U$ with a boundary $B$ of at most $4t$ names inside $U$ has at most $|U\setminus B|$ nonterminal calls and `Call.children_bound` that a call has at most $|U|$ children. |
| [BagGuideSearch](../MathProofs/HasseJump/BagGuideSearch.lean) | `Link.induced_interior` restricts the interior of a link to the induced set and `sideOf_congr` shows that two deletion sets agreeing on the set have the same residual components at its names. `exists_pad` pads a boundary to $4t+1$ marks, `sideOf_apart` shows that two residual components are equal or disjoint, and `components` lists the components off the protected marks. `Call.exists` shows that from a layout of the graph with blocks of at most $p$ vertices the search builds a tree of calls from the empty boundary: the deleted names of the successful test are chosen inside the current set, and every component that is not a private leaf gives a child on a strictly smaller set with the restricted layout. |

The [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-96-replays) checks that one of the two tests succeeds and that its budget holds for each layout in the generated block order and every set of marks on all labelled graphs through five vertices, the soundness, completeness and node bound of the deletion tree on the same graphs with all sets of protected marks and budgets at most two, and runs the search as a tree of calls on every graph through five vertices with a layout and, once per graph with a layout, through six vertices at budget one with single blocks and at budget zero with blocks of three names.

**Remaining steps at that checkpoint.** The recovery of a usable guide from the tree of calls, the enumeration of the colourings and cuts of the first test, the linked decomposition of Section 16.1, the complete leaf procedures of Section 16.3, the fast counts and the end-to-end time bounds remain written. The kernel replay of this tranche ran over the imported base and trusts the external objects, which the fresh replay of tranche 95 checked; it was not repeated from an empty environment. On this toolchain `lean --trust=0` does not send imported declarations to the kernel.

## Tranche 95

**Lean verified on nibbles; kernel replay passed.** The three new modules below compiled afresh with Lean 4.35.0 at `-M24576` with warnings as errors, and the changed umbrella and the full audit compiled afresh. The kernel then replayed every object of the library, the companion modules and the three audit roots: once over the imported external base, and once from an empty environment through `Init`, `Lean` and Mathlib, with 733 unsafe and 4,029 partial external constants added without checking. The [checks](../../VERIFY-196.md#tranche-95-checks) give the logs and the limits. The unrestricted sharper bound remains open.

### The centroid of a marked layout, the covered cut and the branching

[Section 16.2](../../preprints/hasse-jump-treewidth/paper.pdf#page=210) proves the guide construction by assigning the $4t+1$ marks to the leaves of a witnessing layout and choosing a centroid. The three modules use `HasseJump.Frontier.Detour.Guide`.

| Module | Scope |
|---|---|
| [BagGuideCentroid](../MathProofs/HasseJump/BagGuideCentroid.lean) | `Tree` is a rooted binary tree with regions at its leaves and `region` the union below a node. `node` returns the subtree at a position. `Tree.centroid` proves that descending into a child with more than half of the marks stops at a position whose upper side and children hold at most half each. With `4t+1` marks, `Centroid.edge` shows that at a fork centroid some branch has at least $t+1$ and at most $2t$ marks and that the edge into it has at most $3t$ marks on the near side; `fork_not_root` excludes the root once the marks lie in the tree; `leaf_marks` and `leaf_choice` give the $2t$ marks above and the $2t+1$ marks inside a leaf centroid. `Realizes` and `Layout.tree` produce such a tree from a `Layout` derivation of `Detour.Select`, and `node_region` confines the region of a subtree to the region of the tree. |
| [BagGuideCover](../MathProofs/HasseJump/BagGuideCover.lean) | `Route.covered` shows that a route whose ends lie on opposite open sides of a region and whose interior and ends avoid the cover contradicts `Guards`: the first crossing edge has both ends off the cover. `Guards.separate` states that the complement of the cover joins no name of one open side to a name of the other, and `Guards.classes` applies it to the two mark classes of the first test. `classes_off` keeps both classes off the cover. |
| [BagGuideBranch](../MathProofs/HasseJump/BagGuideBranch.lean) | `Spread` is a set grown from one of its members through itself, and `Solution` is a deletion set that avoids the protected marks and leaves at most $p$ vertices in the residual component of each. `mem_sideOf` places a reachable residual vertex in its component, and `Spread.must_delete` shows that every solution deletes an unprotected member of a spread set of $p+1$ vertices through a protected mark. |

The [replay](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-95-replays) checks the descent on every binary tree with one to six leaves under every assignment of one to six marks, the cover equivalence on all labelled graphs through four vertices, and the branching rule on all such graphs with all sets of protected marks and deletion sets.

**Remaining steps at that checkpoint.** Tranche 96 supplied the guide search, budget arithmetic and call bound. Tranche 97 added recovery from confined calls. So do the linked decomposition of Section 16.1, the complete leaf procedures of Section 16.3, the fast counts and the end-to-end time bounds. The kernel replay over the imported base trusts the external objects; the fresh replay checks them too, apart from the unsafe and partial constants that the replay function of Lean 4 skips. On this toolchain `lean --trust=0` does not send imported declarations to the kernel.
