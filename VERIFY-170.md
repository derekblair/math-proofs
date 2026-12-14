# Verification of PR #170

**In progress.** The full proof elaborated in the Lean editor. Fresh compilation, replay, PDF comparison and final CI inspection are pending.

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
