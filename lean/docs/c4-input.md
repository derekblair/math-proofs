# The cost of reading a graph for four-cycle detection

[Paper](../../preprints/c4-input/paper.pdf) · [Source](../../preprints/c4-input/paper.tex) · [Verification](../../VERIFY-168.md) · [Original argument](../../research/c4-input-model-threshold/PROOF.md)

## Result

`C4Input.headline` gives a concrete prime-order instance above **every** vertex threshold. `primeFloor` works for each prime $q$, including $2$. For $v=q^2+q+1$ each side has $v$ vertices, every degree is $q+1$, and $n=2v$, $m=(q+1)v$. The integer bounds $n^3\le 8m^2$ and $m^2\le n^3$ give the claimed scale.

Let $T$ be the probe count on the fixed negative instance and $T_*=\min(T,m)$. For a randomized detector with error at most $1/3$ on each input, the fields of [`Floor`](../MathProofs/C4Input/Main.lean) give

| Access | Conclusion |
| --- | --- |
| One neighbor ID per cell | $m\le 6\,\mathbb E T_*$. A deterministic scan decides the answer in exactly $m$ reads. |
| Arbitrarily aligned $w$-bit windows, $w\ge\ell=\lceil\log_2 n\rceil$ | $m\le6(\lceil w/\ell\rceil+1)\mathbb E T_*$ and $m\ell\le18w\,\mathbb E T_*$. |

This gives worst-case expected lower bounds along an unbounded sequence of sizes. The argument already applies to algorithms accurate on the baseline and the switches alone. For the balanced distribution on these inputs, `mixtureSeparates` converts average error at most $1/3$ to the gap used in `probeBound`.

## How inputs and algorithms are represented

* The two sides use distinct copies of the same projective labels. An `Edge` names a flag of the public baseline. A `Slot` adds the row side. Fixing an arbitrary enumeration of the slots in each row converts these names into ordinary row offsets. Knowing the labels of the original flags can only help a detector.
* An `Input` pairs point slots bijectively with line slots. Each endpoint reads the row ID of its partner. `Simple` means that two pairs never realize the same endpoints. Thus both lists have distinct entries, and a `Cycle` is a rectangle with distinct points and distinct lines. The baseline and all switches use the same slots. Free metadata is fixed.
* `Layout.slot` assigns each field index to a slot. `Layout.bit` encodes that slot's ID using its public position and the bit offset. Arbitrary fixed numbering and padding are allowed. A layout cannot inspect another input value to choose a field's contents. The lower bound quantifies over **every** such layout, including conventional consecutive fields.
* A `Strategy` maps the history of replies to the next address or a Boolean verdict. The seed chooses this entire function, so all local computation, storage and adaptive control are free. `Halts.unique` and `cost_eq` identify the capped cost on terminating paths. A divergent run incurs the full cap and contributes zero to the acceptance indicator.
* `Detects` uses a probability measure on an arbitrary measurable seed space. Real integrals require integrability of the bounded acceptance indicators and capped baseline cost. There is no finite-support, fixed-time, finite-mean or one-sided error hypothesis. The proof bounds the expectation of a smaller cost than the actual probe count.

## Proof map

All declarations below use the namespace `C4Input`.

| Module | Main checks |
| --- | --- |
| [Plane](../MathProofs/C4Input/Plane.lean) | `fieldOrder` identifies Mathlib's projective plane over the prime field. `degrees`, `dualDegrees` and `scale` give its parameters. |
| [Counts](../MathProofs/C4Input/Counts.lean) | `partners` counts $q^3$ legal second flags. `countSwitches` and `marginal` give $mq^3$ switches and $2q^3$ hits per flag. |
| [Presentation](../MathProofs/C4Input/Presentation.lean) | `reciprocal`, `rowSizes`, `crossedSimple`, `fourSlots`, `slotCount`, `noCycle` and `yesCycle` verify the actual lists and verdicts. |
| [Adaptive](../MathProofs/C4Input/Adaptive.lean) | `cover` inducts on a rejecting baseline run. `coupling` integrates the resulting bound for a random seed. |
| [Packed](../MathProofs/C4Input/Packed.lean) | `field_index` localizes every bit. `window_bound` takes the union over the hit sets for the touched fields. |
| [Bounds](../MathProofs/C4Input/Bounds.lean) | `Detects.separates`, `probeBound`, `explicitBound` and `packedBound` implement the probability gap and constants. |
| [Scan](../MathProofs/C4Input/Scan.lean) | `scanUpper` scans the point rows and proves exact correctness in the explicit probe model. |
| [Main](../MathProofs/C4Input/Main.lean) | `planeFloor`, `primeFloor` and `headline` assemble the witnesses and both conclusions. |

## Scope

The scan counts probes. Its free decision rule need not run in linear time. The comparison with [Pant and Williams, §§6–7](https://arxiv.org/html/2606.27727v1#S6) uses their separate word-RAM algorithm. Neither that algorithm nor the [two restricted per-list barriers](../../research/c4-input-model-threshold/packed-operation-models/PROOF.md) is part of the Lean claim. Sorted rows, input-dependent indexes and membership oracles are outside the model. The packed lower bound leaves the proposed $O(n^2\log n/w)$ running time open.

## Checking the family

From `lean/` with the pinned dependencies available, build `MathProofs.C4Input.Main` with Lake. The umbrella `Mathproofs.lean` also imports this module. A small audit file can use

```lean
import MathProofs.C4Input.Main
#print C4Input.Floor
#print C4Input.Detects
#check C4Input.headline
#print axioms C4Input.headline
```
