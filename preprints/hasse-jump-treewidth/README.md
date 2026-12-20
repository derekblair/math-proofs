# Counting minimum-jump extensions is W[1]-hard already at height two

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/HasseJump/Hardness.lean) · [Proof map](../../lean/docs/hasse-jump.md) · [Audit](../../lean/HasseJumpAudit.lean) · [Verification](../../VERIFY-196.md) · [Research note](../../research/reports/2026-11-29-hasse-jump-treewidth/README.md)

A bump of a linear extension of a poset is a pair of consecutive comparable elements, a jump a pair of consecutive incomparable elements. The research note of PR #196 separates finding from counting for the jump number. This paper records the counting side as proved in Lean~4 with Mathlib.

Every finite strict order has a two-level lift: a poset of height two on a lower and an upper copy of each element, whose order relates a lower copy to an upper copy when they are copies of one element or when the lower element covers the upper one in the order. Lean proves:

* the lift is a strict order of height two for every relation, and every comparability of the lift is a cover;
* an order of the lift has at most one bump per element; the orders with that many bumps are exactly the packed orders, whose private pairs are consecutive, and reading the positions of the lower copies of a packed order recovers exactly the dense position maps that respect the covers of the order;
* so the minimum-jump extensions of the lift are as many as the linear extensions of the order (`minJumpCount_lift`). Every minimum-jump extension of the lift has one jump less than the order has elements, and bumps exactly the private pairs (`jumps_minJumpExts_lift`, `nextOf_minJumpExts_lift`);
* the lift of a relation inside a graph of treedepth at most $d$ has Hasse treedepth at most $2d$ (`treedepthLE_lift`), and the lift of a coded poset is computed in polynomial time in every cost model (`pts_liftCode`, `pts_liftPoset`);
* in every cost model, a computation of the number of minimum-jump extensions of height-two posets in time $f(t)\,(|P|+1)^c$, with $t$ the treedepth of the Hasse diagram, gives a computation of the number of linear extensions of every poset in time $g(\operatorname{td}+h)\,(|P|+1)^{c'}$, so every problem of W[1] is FPT (`fpt_of_w1_of_minJump`; on the tree machine, `fpt_of_w1_of_minJump_tree`). The cost model of the Hasse-treedepth paper of PR #191 is imported unchanged and gains no law.

Since treewidth is bounded by treedepth, the same hardness holds with the treewidth of the Hasse diagram as the parameter; that one-line step is not in Lean. The algorithmic side of the note, the preorder dynamic programme and its running time, the signed counting of feasible required-bump sets, the clique-width extensions and both ETH lower bounds are written only; see Section 7 of the paper. The five Lean files of the note are verified by a fresh trust-zero build and a kernel replay; their content is re-proved in the library with the library's definitions. No firstness is claimed; the bipartite ETH bound is Philip and Vågset's. Prior art: Dittmer and Pak proved that counting linear extensions of posets of height two is \#P-complete; Eiben, Ganian, Kangas and Ordyniak proved that counting linear extensions is not fixed-parameter tractable in the treewidth of the cover graph.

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

The source is LaTeX for Tectonic and uses only packages in its cached bundle. Two fresh builds with Tectonic 0.17.0 and a fixed timestamp produced identical PDFs (6 pages). From this directory, let `S` be a fresh absolute scratch directory on the project volume.

```bash
set -euo pipefail
src="$PWD"
export SOURCE_DATE_EPOCH=1797907200
export FONTCONFIG_FILE="$S/fonts.conf"
printf '%s\n' '<fontconfig/>' > "$FONTCONFIG_FILE"
for run in one two; do
  mkdir "$S/$run"
  cp "$src/paper.tex" "$S/$run/"
  (cd "$S/$run" && tectonic --only-cached --untrusted --keep-logs paper.tex)
  pdfinfo "$S/$run/paper.pdf" > /dev/null
done
cmp "$S/one/paper.pdf" "$S/two/paper.pdf"
cmp "$S/one/paper.pdf" "$src/paper.pdf"
sha256sum "$src/paper.tex" "$src/paper.pdf"
```

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) | `747cbd9a4a317eb784238030e876acb8d1757e7546de39f50b23ccd6fd4d5963` |
| [paper.pdf](paper.pdf) | `a455259689f110c9bdeee9e7680f92aaff1f1e076ee36cf4e0a8324cfc01c18e` |

## Citation

```bibtex
@misc{mathproofs2026minjumphard,
  author = {{Math Proofs project}},
  title = {Counting minimum-jump extensions is {W[1]}-hard already at height two},
  year = {2026},
  note = {Preprint, 20 December 2026, math-proofs PR \#196},
  url = {https://github.com/derekblair/math-proofs/pull/196}
}
```
