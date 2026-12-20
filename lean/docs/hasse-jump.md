# Counting minimum-jump extensions at height two

[Paper](../../preprints/hasse-jump-treewidth/paper.pdf) · [Source](../../preprints/hasse-jump-treewidth/paper.tex) · [Verification](../../VERIFY-196.md) · [Research note](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md) · PR #196

```lean
import MathProofs.HasseJump

open HasseJump HasseTreedepth Param in
example (M : CostModel)
    (hmin : FPTComputable M heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    FPTComputable M posets (fun P : Poset => P.code.count) :=
  fpt_of_w1_of_minJump M hmin
```

**The counting side of the note is proved.** The minimum-jump extensions of the two-level lift of a strict order are as many as the linear extensions of the order; the lift has height two, a known optimum and a unique optimal bump set; its Hasse diagram has treedepth at most twice the original; the lift of a coded poset is computed in polynomial time in every cost model. Hence counting minimum-jump extensions is W[1]-hard under FPT Turing reductions on posets of height two, in the treedepth of the Hasse diagram. The cost model, the tree machine, W[1] and the corollary `fpt_of_w1` of the Hasse-treedepth family are imported from [PR #191](hasse-treedepth.md) and gain no law. **The finding side is partly proved** (tranche 2): the objective of the preorder dynamic programme (the path-block lemma in labeling form), the gluing of labelings along a bag, the states and the recurrence, and the bridge between positions and elements; the invariant of the tables, `run = maxBumps` and the running time are not yet proved. The signed counting, the clique-width extensions and the ETH lower bounds of the note are not in Lean.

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

`fpt_of_w1_of_minJump M hmin` composes three facts in every cost model `M`: the lift is computed in polynomial time with parameter at most `2 (td + h)` and size at most twice the original (`heightTwoTd_param`, `heightTwoTd_size`); the count of the poset is the count of the lift; and a time bound is carried along a map with polynomial time, bounded parameter and bounded size, with the monotone majorant `sup f` of the bound in place of the bound. The resulting bound is `(C' + sup f (2k) · 3^c) · (|P| + 1)^(c' + c)` with `k = td + h`. `fpt_of_w1_of_minJump_tree` states it on the tree machine. Treewidth is at most treedepth, so the hardness holds with the treewidth of the Hasse diagram as parameter too; this step is not in Lean.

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

**Not yet proved:** that `init`, `forgetTab`, `join` and `arcStep` preserve `Correct` (the four steps use `stateOf_mem_allStates`, `codeL_mono` and `exists_glue` as stated), the composition over a schedule (`run = maxBumps`), the count of states `b^b 4^b` and the running time `2^{O(t log t)} poly(n)` in a cost model.

## Written only

The invariant of the tables is stated (`Correct`) but its preservation by `init`, `forgetTab`, `join` and `arcStep` is not proved, nor `run = maxBumps`, the `b^b 4^b` bound and the running time; the path-block lemma is proved in its labeling form, its contraction form (acyclic block digraph) is written only; the forest-modulator structure of the lift and the width `2t + 1`; the signed counting of feasible required-bump sets with its cancellation identity; the clique-width extensions and the orientation lemma; the six-cycle reduction from directed feedback vertex set and the thin-Hitting-Set reduction; the exact treewidth parameter. The note's five Lean files check the join step's gluing, the bump bound and the packed-order reading of the note's own definitions, the two-profile property and the extrema tests; see [VERIFY-196.md](../../VERIFY-196.md).

## Scope of the family

Every declaration of the eleven modules is inside `namespace HasseJump`, so the family adds no name to a namespace of Mathlib and no root-level name. `Selection` and `Glue` are imported before `PairLift` in the umbrella. The modules use the three standard axioms only ([HasseJumpAudit.lean](../HasseJumpAudit.lean)).
