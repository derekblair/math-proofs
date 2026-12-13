# Sharp dyadic cycle bounds in regular A₅ lifts

[Paper](../../preprints/a5-lifts/paper.pdf) · [TeX](../../preprints/a5-lifts/paper.tex) · [Lean entry point](../MathProofs/A5Lifts.lean) · [Verification](../../VERIFY-154.md) · [Original investigation](../../research/erdos-gyarfas/a5-lifts/)

Import `MathProofs.A5Lifts`. All names below use namespace `A5Lifts` unless qualified.

## Public results

In the [main module](../MathProofs/A5Lifts/Main.lean), `Cycle G n` means there are a vertex `u` and a Mathlib walk `p : G.Walk u u` with `p.IsCycle` and `p.length = n`. A dyadic length is $2^k$ for $k\ge 2$. The first is the least such length of a simple cycle. Other cycle lengths may be present.

| Theorem | Content |
| --- | --- |
| `k33_bound` | For any edge voltages in `alternatingGroup (Fin 5)` on $K_{3,3}$, with reversed edges labelled by inverses, a simple cycle of length 4, 8 or 16 exists. |
| `cube_bound` | The same result on $Q_3$ with lengths 4, 8, 16 or 32. |
| `k33_attained`, `cube_attained` | Connected examples attain 16 and 32 respectively. |
| `first32_iff` | In cube tree coordinates, having first length 32 is equivalent to lacking all three smaller dyadic lengths. |
| `cube_sharp` | The set of ordered five-tuples with first length 32 has `Set.ncard` equal to 960. Every such lift is connected. |
| `cube_orbits`, `parameter_injective` | Each such tuple has a unique expression as a simultaneous conjugate of one of the sixteen representatives, including uniqueness of the conjugator. |

The universal bounds allow disconnected lifts. The orbit count uses only simultaneous conjugation in $A_5$. In particular there is no quotient by base automorphisms or graph isomorphisms. The counts of assignments whose *first* dyadic lengths are 4, 8 and 16 in the final section of the paper are independent calculations outside the formal result.

## Coordinates

The three upstream modules in [ErdosGyarfas/LinearC3](../MathProofs/ErdosGyarfas/LinearC3/) supply the base graphs (`Base`), the equivalence between injective cyclic vertex sequences and Mathlib simple cycles (`Collision`), and the group-valued voltage lift and gauge reductions (`VoltageLift`). The reductions `EGLinearC3.gauge_reduction_K33` and `EGLinearC3.gauge_reduction_Q3` work for arbitrary groups. The current proof uses them with the actual alternating group.

An edge $uv$ takes sheet $s$ to $s\alpha_{uv}$. Products compose permutations from right to left. The potential $h_v$ is the product along the tree path from 0 to $v$. The new label is $h_u\alpha_{uv}h_v^{-1}$, with the sheet at $v$ changed to $sh_v^{-1}$. In particular tree labels become the identity. Write `uv` for the oriented pair going from digit `u` to digit `v`.

| Base | Vertex convention | Tree | Chords in order |
| --- | --- | --- | --- |
| $K_{3,3}$ | parts `012` and `345` | `03 04 05 13 23` | `14 15 24 25` |
| $Q_3$ | binary numbers 0–7, one-bit changes | `01 02 04 13 15 26 37` | `23 45 46 57 67` |

[Tables](../MathProofs/A5Lifts/Tables.lean) and [Group](../MathProofs/A5Lifts/Group.lean) implement the zero-based lexicographic numbering of even permutations by images on the five letters. For each index the square of a permutation gives the element. Its even sign follows from being a square. The checked inverse maps certify the permutations. Distinctness and `card_A` give the bijection via `elem_inj` and `elem_surjective`. The six-bit lookup tables are justified by `elem_mul` and `elem_rev`. The proof only needs a bijective numbering with those operations and `elem 0 = 1`.

## How to read the coverage certificates

A prefix fixes the first few chords in the order above. The invariant `Covered B rs xs` says that every completion of `xs` has a cycle of length 4, 8 or 16, or belongs to the simultaneous conjugacy orbit of some entry of `rs`.

1. [Walk](../MathProofs/A5Lifts/Walk.lean) encodes $(u,a_t)$ by `64*u+t`. Pack consecutive vertices in nine-bit fields starting at the low end of a natural number `w`. `checkWalk_sound` proves that acceptance gives a simple cycle in every completion. It checks the cyclic edge back to the start, validates each vertex, rejects missing chords and uses a bit set for distinctness of the full vertices.
2. [Cover](../MathProofs/A5Lifts/Cover.lean) checks one entry `z` per next label `a`. If `z ≥ 60`, `z % 64` must be 4, 8 or 16 and `z / 64` supplies the walk. If `z < 60` it names a group element fixing the prefix by conjugation and sending `a` to a named child. This also conjugates the arbitrary remaining suffix. `covered_step` transports the child's conclusion back. The identity suffices for an entry already indexing a child.
3. [K33](../MathProofs/A5Lifts/K33.lean) uses an empty exceptional list. [Cube](../MathProofs/A5Lifts/Cube.lean) uses [Cube1](../MathProofs/A5Lifts/Cube1.lean), [Cube16](../MathProofs/A5Lifts/Cube16.lean) and [Cube17](../MathProofs/A5Lifts/Cube17.lean), named by their first label. At a full prefix, `covered_end` checks membership in [Exceptions](../MathProofs/A5Lifts/Exceptions.lean). The two empty-prefix results are `coverK` and `coverQ`.

| Base | Branching rows by depth | 4-cycle entries | 8-cycle entries | 16-cycle entries | Conjugations | Full children |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| $K_{3,3}$ | 1, 3, 8, 20 | 99 | 1,343 | 382 | 96 | 0 |
| $Q_3$ | 1, 3, 25, 84, 24 | 153 | 2,658 | 5,124 | 285 | 16 |

These are unweighted counts of proof steps. An early cycle can apply to many completed assignments. A cycle used here need not be shortest.

## Exclusion, connectedness and counting

* [Minimal](../MathProofs/A5Lifts/Minimal.lean) specializes the half-path argument from [LinearC3/Sharpness](../MathProofs/ErdosGyarfas/LinearC3/Sharpness.lean). Rotate a putative $2h$-cycle to a least projected vertex $m$ and left-translate its sheet to the identity. Enumerating all simple $h$-edge paths in the part over vertices at least $m$ includes both halves. Equal endpoints stay together through five binary splits on the terminal sheet. If every pair with the same endpoint shares an interior vertex, `noShortCycleMITM_sound` rules out this length.
* [Connected](../MathProofs/A5Lifts/Connected.lean) packs a nine-bit parent and seven-bit height at offset `16*x` for vertex code `x`. The parent of every nonzero vertex must be adjacent and strictly lower. Descent proves reachability from the root.
* [Examples](../MathProofs/A5Lifts/Examples.lean) checks the $K_{3,3}$ tuple `[1,4,4,15]` and cube rows 0 and 8 directly. [Symmetry](../MathProofs/A5Lifts/Symmetry.lean) certifies graph isomorphisms $(u,s)\mapsto(f(u),st_u)$ by checking the base permutation and $a_{uv}t_v=t_u b_{f(u)f(v)}$ on all edges. Fourteen such maps transport the results. `literalWalks_ok` additionally checks all sixteen 32-cycle witnesses, packed from the [projected walks](../../research/erdos-gyarfas/a5-lifts/a5-witnesses.txt).
* [Orbit](../MathProofs/A5Lifts/Orbit.lean) checks all $16^2\cdot60$ representative and conjugator triples. The only matches are a row with itself under the identity. Thus the map `parameter` from `Fin 16 × A` to tuples is injective. Its range is exactly the exceptional set by `exceptional_iff`.

The fixed natural numbers in these files are certificate data. All finite proof checks use Lean reduction, including `decide +kernel`. Rebuilding the proofs requires no external search program.
