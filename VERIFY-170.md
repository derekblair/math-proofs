# Verification of PR #170

**PASS.** The zero-sum product theorem is proved in Lean under exactly the stated tree, labeling and slot hypotheses. The proof includes Hall’s permutation argument and uniqueness for unordered edges. The [four-page paper](preprints/kotzig-product/paper.pdf) matches the checked source.

## Claim audited

The [submitted statement](research/kotzig-cyclic-rho-product/README.md) at `329d461a62a2c1322bcada7ea0169bf5164359bd` concerns two already $\rho$-labeled trees. After the union with master `da5b02b57332d8bb6ef0ba17f49e68acb5c378a1`, the new [Lean family](lean/MathProofs/KotzigProduct.lean) proves the closure and the actual cyclic decomposition. The original [arithmetic file](research/kotzig-cyclic-rho-product/Fiber.lean) did not supply the permutation theorem or construct the graph. The new family imports Mathlib and its own modules only. All five entries of the original dossier's checksum list passed `sha256sum -c SHA256SUMS`. I treated dossier scripts as data throughout.

The [proof map](lean/docs/kotzig-product.md) links the formal steps to the [paper](preprints/kotzig-product/paper.tex). In particular I checked these points against the definitions.

* `Rho` requires an injection on vertices and a bijection from oriented edges to nonzero residues. By `Rho.order` the positive input moduli are necessarily $q=2k+1$ and $m=2n+1$.
* `product` accepts any root and any function from the $q$ slots to the core vertices with zero label sum. `hall_iff` constructs both permutations internally. The argument permits repeated slots, composite $q$ and shared factors of $m$ and $q$.
* `place_eq_iff` rules out extra identifications. The adjacency definition is exactly the union of core and placed edges. In `lifted_copy` the low representatives contribute a fixed difference, which avoids any assumption about preservation of addition by a section.
* `product` returns a tree with $k+qn$ edges and a single labeling witnessing both `Rho` and `Cyclic`. The latter quantifies over unordered edges via `Sym2`, with uniqueness of the pair consisting of the translation and the source edge. `product_same` covers the constant slot function.
* This is a closure result. It makes no assertion that all trees have such labelings or that zero sum is necessary for arbitrary labelings.

## Independent finite checks

I enumerated the two-permutation differences over the cyclic groups of orders 1 through 5 and compared sets with all zero-sum lists. The counts agreed exactly at 1, 2, 9, 64 and 625. Separately I enumerated all ordered zero-sum slot tuples and all roots for the four rows below. For each tuple I chose the first lexicographic permutation with distinct differences, formed the actual vertex labels and edges, and checked vertex injection, signed multiplicities, and the complete multiset of all translated unordered edges against all two-element subsets. These independent checks ran in isolated scratch space and exited 0.

| Core, attached tree | $q,m$ | Cases | Using more than one core vertex | Unordered edges per case |
| --- | --- | ---: | ---: | ---: |
| Path, path | 5, 5 | 159 | 150 | 300 |
| Path, fork | 5, 9 | 265 | 250 | 990 |
| Single edge, fork | 3, 9 | 10 | 0 | 351 |
| Star, star | 7, 7 | 9,032 | 9,016 | 1,176 |
| Total | | 9,466 | 9,416 | |

Here the path has labels $(0,2,1)$ in order. The fork has edges $01,02,03,34$ with labels $(0,4,3,2,1)$ in vertex order. The star has center 0 and leaves 1, 2, 3, all labeled by their indices, as are the endpoints of the single edge.

## Fresh verification on 14 December 2026

The checked Lean and TeX sources are those at `1e215d4debb49d583951f548a5a1417965f14dc8`. The completion commit adds the PDF and updates this report. Lean was `4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). All nine dependency revisions matched the repository manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

I used the shared build lock, checked free space before each build, and compiled into an empty output directory on the workshop volume. The search path contained just this output and the prebuilt libraries of the pinned dependencies in addition to the toolchain. From the repository root the per-file command was

```sh
lean -j4 --trust=0 -DwarningAsError=true -R lean -o "$object" "$file"
```

The order was Imports, Hall, Rho, Attachment, Digits, Lift, Main, then the umbrella. All eight commands exited 0 with empty diagnostics. The SHA-256 of the eight-file checksum list was `bf401fd9256fb390a0a8d76a86f842f932de7c8d2ff6841853ca9d5586df5953`. The list was unchanged after compilation and replay. To reproduce that list's digest use the following command from the repository root.

```sh
LC_ALL=C sha256sum lean/MathProofs/KotzigProduct/*.lean lean/MathProofs/KotzigProduct.lean | sha256sum
```

* The import probe ran with `lean --trust=0 -DwarningAsError=true` and exited 0. It printed the two predicates, checked both product signatures, and queried each declaration below with `#print axioms`.
* `LEAN_NUM_THREADS=1 taskset -c 15 leanchecker --verbose MathProofs.KotzigProduct` exited 0. The replay list matched all eight modules exactly.
* Searching the umbrella, all seven family files and the submitted `Fiber.lean` for `sorry`, `admit`, `native_decide`, and declarations marked `axiom`, `unsafe` or `opaque` gave zero matches (grep exit 1).

```text
'KotzigProduct.hall_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotzigProduct.Rho.order' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotzigProduct.Rho.cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotzigProduct.place_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotzigProduct.attach_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotzigProduct.level_diff_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotzigProduct.label_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotzigProduct.lifted_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotzigProduct.product' depends on axioms: [propext, Classical.choice, Quot.sound]
'KotzigProduct.product_same' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Paper and CI

I ran three passes of `pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex` in each of two separate directories, with `SOURCE_DATE_EPOCH=1797206400` and the local `alexgshaw/overfull-hbox:20251031` image offline. Both builds exited 0. Neither final pass reported warnings or box problems. The two PDFs and the checked-in PDF compared byte for byte (cmp exit 0). I inspected all four rendered pages.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/kotzig-product/paper.tex) | `0b3797103c3e6086e636623892d808ddc8ff795588aeacbd990df8b9a87ea6a5` |
| [paper.pdf](preprints/kotzig-product/paper.pdf) | `be649549b58b8fe81fe5d624ccd706f80c3c008940cb67d094ec062488a8862e` |

The [PR checks](https://github.com/derekblair/math-proofs/pull/170/checks) track the push and pull-request jobs for the current head. The scoped build and replay above cover the full family independently of the repository's default CI target.
