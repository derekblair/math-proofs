# Orthogonal lines in Kirkman systems of order 27

[Paper](../../preprints/kirkman-27/paper.pdf) · [TeX](../../preprints/kirkman-27/paper.tex) · [Lean entry point](../MathProofs/Kirkman27.lean) · [Verification](../../VERIFY-166.md)

Import `MathProofs.Kirkman27` and open `Kirkman27`. A role is a parallel class of the base resolution. A transversal is a parallel class using one block from each of nine retained roles. An orthogonal line partitions all 81 retained blocks into nine transversals. In both theorems the block numbering is chosen once, before quantifying over the proposed second resolutions or retained masks.

## Cyclic triple systems

[Regular](../MathProofs/Kirkman27/Regular.lean) proves the following in `Kirkman27.Cyclic`.

```lean
theorem regular (B : Nat → Prop) (h : Link B) :
    ∃ j u v, Units u v = true ∧ (∀ p, B p ↔ Hit (linkOf (seeds j) u) p) ∧
      ∀ R T, ¬ Orthogonal (develop (seeds j) v) R T
```

Use the regular action to label points by residues modulo 27. The link records `32*x+y` exactly when the origin, `x` and `y` are a block. The predicate `Link` requires a perfect matching on the nonzero residues closed under changing the origin and reversing the two entries. It describes the whole system because every block translates to one through zero. The equality of links in the conclusion identifies the input system in its original point labels. The unit `u` scales the starter and `v` pulls back point columns. Neither acts as a constraint on the resolution.

* [Origin](../MathProofs/Kirkman27/Origin.lean) checks all possible link pairs and the dictionary of 97 partial matchings. `reduceLink` takes the matching to a cover of 26 columns. `identify_all` checks the complete expansion, including the short orbit. [Differences](../MathProofs/Kirkman27/Differences.lean) and [Cyclic](../MathProofs/Kirkman27/Cyclic.lean) also give the reduction via the twelve full-orbit differences.
* [Unindexed](../MathProofs/Kirkman27/Unindexed.lean) treats `R` and `T` as predicates on arbitrary block sets. `Orthogonal` is deliberately a necessary condition. The second family may overlap and any support size is permitted. Its members must share one support, meet rows at most once, and cover each touched row. Excluding even this condition excludes every orthogonal line.
* [Cyclic0](../MathProofs/Kirkman27/Cyclic0.lean) through [Cyclic7](../MathProofs/Kirkman27/Cyclic7.lean) establish completeness of the parallel class indices, verify translation, and discharge every first-row case. [Translate](../MathProofs/Kirkman27/Translate.lean) transports a hypothetical configuration to a possibly different resolution. [Resolve](../MathProofs/Kirkman27/Resolve.lean) uses descent on its least index. [Grid](../MathProofs/Kirkman27/Grid.lean) proves the missing-block deletion and the split on membership in the support.

## Order thirteen on a resolved system

[Main](../MathProofs/Kirkman27/Main.lean) opens `Kirkman27.Rotational` and proves

```lean
theorem order13 (D : Design) (A : Action D) :
    ∃ (Q : Chart D) (s t : Nat), Names Q.firstClass s ∧ Coordinates s (selected t) ∧
      Cover starters (selected t) ∧
      ∀ r, (Feasible t r ↔ Line t r) ∧
        (Line t r ↔ t = code winner ∧ Intrinsic r) ∧
        (Line t r → Affine t ∧ ThreeCliques t r)
```

[Design](../MathProofs/Kirkman27/Design.lean) colours every pair of 27 points by its base role. Each colour has two neighbours at each vertex and closes triangles. This encodes a resolution exactly. The diagonal is immaterial. [Action](../MathProofs/Kirkman27/Action.lean) assumes a moving point, the thirteenth power identity, and a permutation of roles compatible with the pair colours. It proves existence of a fixed point, a role cycle and a chart. The partners of the fixed point in each role give the two point layers.

1. [Triples](../MathProofs/Kirkman27/Triples.lean), [Colour](../MathProofs/Kirkman27/Colour.lean) and [Chart](../MathProofs/Kirkman27/Chart.lean) construct the first class and prove the actual developed pair conditions, including uniqueness. [Orbits](../MathProofs/Kirkman27/Orbits.lean), [Encode](../MathProofs/Kirkman27/Encode.lean) and [First](../MathProofs/Kirkman27/First.lean) convert these to a 48-column cover, preserving the initial triangles via `Names`.
2. [Starter](../MathProofs/Kirkman27/Starter.lean) checks the full 1,640-triangle enumeration. [Pure](../MathProofs/Kirkman27/Pure.lean) forces a single-layer triangle. [Change](../MathProofs/Kirkman27/Change.lean) checks both generators of `Coordinates` against the triangles and the matrix. [Normalize](../MathProofs/Kirkman27/Normalize.lean) descends to fourteen possible first triangles. The `Start` modules and [Slices](../MathProofs/Kirkman27/Slices.lean) cover all branches. The 821 listed presentations include repetitions up to isomorphism. The proof needs only coverage.
3. [Transversal](../MathProofs/Kirkman27/Transversal.lean) represents a transversal by the role of its unique infinity block and the remaining eight blocks translated back by that role. The second coordinate is an exact cover with additional exclusions for role clashes. `absolute` restores the original block indices. [Scans](../MathProofs/Kirkman27/Scans.lean) joins certificates covering all indices from 0 through 820. A leaf must either belong to the affine orbit or miss a fixed eligible block determined by the presentation and role mask. Every possible infinity role is tested.
4. [Partition](../MathProofs/Kirkman27/Partition.lean) requires pairwise disjoint classes and equivalence between use of a block and retention of its role. [Affine](../MathProofs/Kirkman27/Affine.lean) checks the point bijection, all directions, all projective normals and the actual omitted adjacencies. [Rotational](../MathProofs/Kirkman27/Rotational.lean) combines the obstruction and partition. `positive` additionally checks that the winning starter itself is a cover and the thirteen exhibited masks are distinct.

[Doubled](../MathProofs/Kirkman27/Doubled.lean) checks that having a closed layer is invariant under the coordinate moves. In the winner both layers contain a pair whose third point lies outside that layer. Hence `Rotational.doubled` excludes the cyclic double construction, even for the weaker coverage test.

[Count](../MathProofs/Kirkman27/Count.lean) proves that the normalized list has no duplicate or missing transversal. For each of the thirteen masks, the role of the infinity block is uniquely determined for each entry. `numberOfTransversals` gives a bijection with the 648 indices.

Role bit 0 is the least significant bit. The positive representative retains mask 1917 and omits roles 1, 7, 11 and 12. A direction or normal is represented by the smaller base-three code of its two nonzero vectors.

## What the kernel checks

[Cover](../MathProofs/Kirkman27/Cover.lean) proves soundness once for all search layers. `Hit s i` is bit `i` of the natural number `s`. `Cover` requires permitted rows, coverage of each mandatory column and pairwise compatibility. [Incidence](../MathProofs/Kirkman27/Incidence.lean) transposes sparse rows. `hit_col` and `hit_clash` identify the resulting bits with their combinatorial meanings.

The low seven bits at an internal node select the mandatory column. Each sibling record contains an 11-bit row, a 24-bit length in bits and the indicated subtrace, in that order from the low end. These hints have no correctness premise. Each child consumes the indicated bit from the options, and `branches_sound` requires every live option to be handled. A terminal classified by the leaf test must have no remaining live row. `walk_sound` propagates containment, coverage of all unchosen solution rows by live rows, and the candidate intersection invariant. In particular an early terminal or skipped alternative cannot authenticate an incomplete search.

[Trace](../MathProofs/Kirkman27/Trace.lean) reads hexadecimal strings into natural literals. The lengths and decoding are outside the argument for soundness. These numbers supply witnesses to the same checked tests as an ordinary numeral. The theorem statements require neither a trusted generator nor published census counts. The counts in the paper are independent checks. The original investigation is preserved [here](../../research/tomar-cyclic-sts27-orthogonal-line/README-CYCLIC.md).
