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

**The counting side of the note is proved.** The minimum-jump extensions of the two-level lift of a strict order are as many as the linear extensions of the order; the lift has height two, a known optimum and a unique optimal bump set; its Hasse diagram has treedepth at most twice the original; the lift of a coded poset is computed in polynomial time in every cost model. Hence counting minimum-jump extensions is W[1]-hard under FPT Turing reductions on posets of height two, in the treedepth of the Hasse diagram. The cost model, the tree machine, W[1] and the corollary `fpt_of_w1` of the Hasse-treedepth family are imported from [PR #191](hasse-treedepth.md) and gain no law. **The finding side is written only**: the preorder dynamic programme and its running time, the signed counting, the clique-width extensions and the ETH lower bounds of the note are not in Lean.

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

## Written only

The path-block lemma and the preorder dynamic programme on a nice tree decomposition (states, recurrence, the `b^b 4^b` bound); the forest-modulator structure of the lift and the width `2t + 1`; the signed counting of feasible required-bump sets with its cancellation identity; the clique-width extensions and the orientation lemma; the six-cycle reduction from directed feedback vertex set and the thin-Hitting-Set reduction; the exact treewidth parameter. The note's five Lean files check the join step's gluing, the bump bound and the packed-order reading of the note's own definitions, the two-profile property and the extrema tests; see [VERIFY-196.md](../../VERIFY-196.md).

## Scope of the family

Every declaration of the seven modules is inside `namespace HasseJump`, so the family adds no name to a namespace of Mathlib and no root-level name. The modules use the three standard axioms only ([HasseJumpAudit.lean](../HasseJumpAudit.lean)).
