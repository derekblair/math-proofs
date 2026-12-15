# A zero-sum cyclic product for Kotzig’s tree decomposition

[Paper](../../preprints/kotzig-product/paper.pdf) · [Source](../../preprints/kotzig-product/paper.tex) · [Verification](../../VERIFY-170.md) · [Umbrella](../MathProofs/KotzigProduct.lean) · [Original claim](../../research/kotzig-cyclic-rho-product/README.md)

```lean
import MathProofs.KotzigProduct

#check KotzigProduct.product
#check KotzigProduct.product_same
#check KotzigProduct.hall_iff
#check KotzigProduct.Rho.cyclic
```

## What the theorem gives

Take finite trees `S` and `T` with labelings `g : A → ZMod q` and `f : V → ZMod m` satisfying `Rho`. A labeling must be injective, and taking the difference in both directions on every edge must give each nonzero residue once. For positive moduli, `Rho.order` forces `q = 2k + 1` and `m = 2n + 1`, where the trees have `k` and `n` edges.

Choose a root `r : V` and a slot function `a : ZMod q → A`. The single condition on the slots is `(∑ i, g (a i)) = 0`. In [Main.lean](../MathProofs/KotzigProduct/Main.lean), `product` proves all of the following.

* Identifying each copy's root with `a i` yields a tree with `k + q * n` edges.
* This tree has a `Rho` labeling in `ZMod (m * q)`.
* Under this same labeling, each unordered pair of distinct residues has exactly one preimage consisting of a translate and an unordered edge of the tree.

Slots may repeat. Use `product_same` for a constant slot function. Neither a permutation witness nor a coprimality hypothesis is required. The theorem covers the stated positive edge counts and also allows singleton factors. For two positive edge counts the construction has composite host order. It gives no all-orders conclusion.

## Reading the proof

| Paper | Lean module | Key step |
| --- | --- | --- |
| §1 | [Rho](../MathProofs/KotzigProduct/Rho.lean) | `diff` uses Mathlib darts. `rho_of_enumeration` turns injectivity on a surjective list of darts of the right size into exact coverage. `Rho.cyclic` orients a target pair and proves uniqueness back in `Sym2`. |
| §2 | [Hall](../MathProofs/KotzigProduct/Hall.lean) | `hall_iff` proves [Hall’s criterion](https://doi.org/10.1090/S0002-9939-1952-0050579-7) in any finite abelian group. In `repair`, the shrinking set `U` is the paper’s \(D\). |
| §3 | [Attachment](../MathProofs/KotzigProduct/Attachment.lean) | `Vertex` is the disjoint union of the core and the indexed nonroot vertices. `place_eq_iff` characterizes all identifications. `attach` specifies the edges and `liftDart_surjective` accounts for all orientations. `attach_tree` combines connectivity with the edge count. |
| §3 | [Digits](../MathProofs/KotzigProduct/Digits.lean) | `high` embeds by multiplication by \(m\), `low` reduces modulo \(m\), and `digit` takes least representatives. In `level_diff_injective`, root edges use Hall’s permutation and other edges use oddness of \(q\). |
| §3 | [Lift](../MathProofs/KotzigProduct/Lift.lean) | `label_place` includes the root. `lifted_copy` keeps the difference of the two representatives fixed, so a carry does not change the separation of copies. `label_injective` and `lifted_injective` prove the two required injections. |
| §§3–4 | [Main](../MathProofs/KotzigProduct/Main.lean) | `product` applies Hall’s criterion, counts the dart indices, derives the edge count from the output labeling and concludes the tree and translate claims. `product_same` uses \(q x=0\) in the core group. |

## Example with shared factors

Use the path labeled `(0, 2, 1)` for each tree, rooting the attached path at the first vertex. The slot labels `(0, 0, 2, 2, 1)` sum to zero modulo five. Taking `p = (0, 2, 1, 3, 4)` gives differences `(0, 2, 4, 1, 3)`. The paper lists the resulting five paths. The core and copies have twelve edges altogether, whose 25 shifts give the 300 edges of the complete graph.
