# Counting linear extensions near Hasse star forests

[Paper (6 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/HasseStarForest/OracleResidue.lean) · [Volume](../../lean/MathProofs/HasseStarForest/OraclePolytope.lean) · [Stanley](../../lean/MathProofs/HasseStarForest/StanleyIdentity.lean) · [Proof map](../../lean/docs/hasse-star-forest-linear-extensions.md) · [Verification](../../VERIFY-194.md)

A [research record](../../research/reports/2026-11-29-hasse-star-forest-hardness/README.md) writes a reduction making the exact counting of linear extensions **#W[1]-hard** under FPT Turing reductions even when a supplied set of $O(k^2)$ anchors deletes the undirected Hasse graph down to a disjoint union of stars. The written proof is not a Lean theorem. This paper records what is checked: its **analytic step**, including the volume of the order polytope and Stanley's identity, without hypotheses.

Items are arcs between anchors with positive sizes; the query poset has an anchor chain, one root per item with private predecessors, and padded private labels below each anchor. Fixing the anchors, the order polytope's volume times the product of the item sizes is one polynomial $F$ integrated over the ordered anchor simplex. The kernel checks, for every finite item set:

* **Theorem A.** The ordered moment of $F$ is the signed sum $\sum_S(-1)^{|S|}\prod_t\bigl(tp+(L_t(S)-T)\bigr)^{-1}$ over item subsets, with $L_t(S)$ the load across the cut behind anchor $t$.
* **Theorem B.** $K!\,p^K$ times the signed sum reduces modulo $p$ to the signed number of subsets of load $T$ on every cut, which are the conserving selections.
* **Theorem C.** The poset has $n=Kp-T+S$ labels, $v_p(n!)=K$ and $n!=p^K u$ with $u$ a unit.
* **Theorem D.** $K!\,n!$ times the ordered moment reduces to $u$ times the signed count.
* **Theorem F.** The order polytope of the query poset is compact and its volume $V$ satisfies $V\prod d=F$'s ordered moment: the padding labels, the private predecessors and the roots are integrated out by Fubini's theorem, and the anchors carry the ordered-simplex integral.
* **Theorem S (Stanley).** For every finite poset the volume of the order polytope is $e(P)/n!$: the order polytope is the union of the chambers of its linear extensions, each the ordered simplex in other coordinates, of volume $1/n!$, and two chambers meet only in a hyperplane, of volume zero.
* **Theorem E.** $K!\,(\prod d)\,e(P)$ reduces to $u$ times the signed count, and $e(P)\equiv(K!\prod d)^{-1}u\,\mathrm{signedCount}\pmod p$.

Every analytic step is checked without hypotheses. The combinatorial half of the reduction (conserving subsets against multicolored cliques), its parameter bounds and reconstruction, the completeness of the normal form and the #W[P] upper bound are written only; Lean checks their local lemmas.

The first version of this note (17 December 2026) stated Theorem E with $\sum d$ in the place of $\prod d$ and under two hypotheses, in the paper and in the Lean definition `VolumeIdentity`; each item's root integral contributes $1/d_e$, so the factor is the product. The smallest fixture has one unit item and does not distinguish the two. The correction is recorded in the verification.

Eiben, Ganian, Kangas and Ordyniak (ESA 2016; Algorithmica 81, 2019) showed that counting linear extensions has no FPT algorithm by cover-graph treewidth unless W[1] = FPT, by a Turing reduction from the *decision* problem Equitable Coloring, and posed the sharpening to #W[1]-hardness and the status of larger parameters as questions. The record's reduction addresses those two questions; it is not refereed.

## Lean statements

```lean
import MathProofs.HasseStarForest.OracleResidue

example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]
    (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ)
    (hd : ∀ e, 0 < d e) (hfwd : HasseStarForest.Cut.Forward src dst) :
    (volume (HasseStarForest.OrderPolytope.orderPolytope
        (HasseStarForest.OracleResidue.oracleLe src dst (IntervalStarOracleSize.starLeaves d)
          (IntervalStarOracleSize.dummyLeaves p T dst d)))).toReal
      = ((HasseStarForest.OracleResidue.oracleVolume src dst d T p : ℚ) : ℝ) :=
  HasseStarForest.OracleResidue.volume_oraclePolytope src dst d T p hd hfwd

example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]
    (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ)
    (D : Fin K → ℕ)
    (hD : ∀ i, (D i : ℤ) =
      IntervalStarConstruction.pad (p : ℤ) T (IntervalStarOracleSize.beta dst d) i.val)
    (hfwd : HasseStarForest.Cut.Forward src dst) :
    HasseStarForest.OrderedIntegral.orderedMoment
        (HasseStarForest.ItemPolynomial.oraclePoly ℚ src dst d D)
      = HasseStarForest.SignedFilter.signedSum src dst d T p :=
  HasseStarForest.ItemPolynomial.orderedMoment_oraclePoly src dst d T p D hD hfwd

example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E] (src : E → Fin K)
    (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ) [Fact p.Prime]
    (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e : ℕ) : ℤ) < (p : ℤ)) (hd : ∀ e, 0 < d e)
    (hfwd : HasseStarForest.Cut.Forward src dst)
    (hlo : T ≤ IntervalStarOracleSize.sinkMass dst d)
    (hhi : IntervalStarOracleSize.sinkMass dst d < T + (p : ℤ)) :
    ∃ u : ℕ, (Fintype.card (IntervalStarOracleSize.Oracle p T dst d)).factorial = p ^ K * u ∧
      ((u : ℕ) : ZMod p) ≠ 0 ∧
      IntervalPrimeFilter.Reduces p
        ((((K.factorial : ℕ) : ℚ) *
          (((Fintype.card (IntervalStarOracleSize.Oracle p T dst d)).factorial : ℕ) : ℚ) *
          HasseStarForest.OracleResidue.oracleMoment src dst d T p))
        (((u : ℕ) : ZMod p) * HasseStarForest.SignedFilter.signedCount src dst d T) :=
  HasseStarForest.OracleResidue.normalizedMoment_reduces src dst d T p hpT hKp hK hp hd hfwd hlo hhi
```

Stanley's identity is `StanleyIdentity.volume_orderPolytope_eq` and, for the oracle poset, `StanleyIdentity.oracle_stanleyIdentity`; Theorem E is `StanleyIdentity.oracleResidue` and `StanleyIdentity.oracleResidue_zmod`. `OracleResidue.VolumeIdentity` is proved as `OracleResidue.volumeIdentity` from `OracleResidue.volume_oraclePolytope`, and `OracleResidue.StanleyIdentity` by `oracle_stanleyIdentity`.

```lean
example {X : Type*} [DecidableEq X] [Fintype X] [PartialOrder X] :
    (volume (HasseStarForest.OrderPolytope.orderPolytope (X := X) (· ≤ ·))).toReal
      = ((Nat.card (HasseStarForest.OracleResidue.LinearExtensions X (· ≤ ·)) : ℕ) : ℝ)
        / ((Fintype.card X).factorial : ℝ) :=
  HasseStarForest.StanleyIdentity.volume_orderPolytope_eq

example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E] (src : E → Fin K)
    (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ) [Fact p.Prime]
    (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e : ℕ) : ℤ) < (p : ℤ)) (hd : ∀ e, 0 < d e)
    (hfwd : HasseStarForest.Cut.Forward src dst)
    (hlo : T ≤ IntervalStarOracleSize.sinkMass dst d)
    (hhi : IntervalStarOracleSize.sinkMass dst d < T + (p : ℤ)) :
    ∃ u : ℕ, (Fintype.card (IntervalStarOracleSize.Oracle p T dst d)).factorial = p ^ K * u ∧
      ((u : ℕ) : ZMod p) ≠ 0 ∧
      ((HasseStarForest.OracleResidue.extensionCount src dst d T p : ℕ) : ZMod p) =
        (((K.factorial * (∏ e, d e) : ℕ) : ZMod p))⁻¹ * ((u : ℕ) : ZMod p) *
          (HasseStarForest.SignedFilter.signedCount src dst d T : ZMod p) :=
  HasseStarForest.StanleyIdentity.oracleResidue_zmod src dst d T p hpT hKp hK hp hd hfwd
    hlo hhi
```

## Rebuilding the paper

The diagram is drawn with raw PDF operators inside the TeX source. The paper is LaTeX with Latin Modern fonts, built here with Tectonic 0.17.0 in untrusted mode from a local copy of its file bundle. Two fresh builds with a fixed timestamp produced identical six-page PDFs, also identical to the committed file. From this directory, let `S` be a fresh absolute scratch directory on the project volume, `T` the Tectonic executable and `C` a cached bundle directory for `TECTONIC_CACHE_DIR`.

```bash
set -euo pipefail
src="$PWD"
exec 9< "${LOCK:-/tmp/math-lean-build.lock}"
flock -x 9
export SOURCE_DATE_EPOCH=1797552000
mkdir -p "$S/tmp"
for run in one two; do
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
  mkdir "$S/$run"
  cp "$src/paper.tex" "$S/$run/"
  printf '%s\n' '<fontconfig/>' > "$S/$run/fonts.conf"
  (cd "$S/$run" && TMPDIR="$S/tmp" FONTCONFIG_FILE="$S/$run/fonts.conf" TECTONIC_CACHE_DIR="$C" \
     "$T" --only-cached --untrusted --keep-logs paper.tex)
done
cmp "$S/one/paper.pdf" "$S/two/paper.pdf"
cmp "$S/one/paper.pdf" "$src/paper.pdf"
pdfinfo "$src/paper.pdf"
sha256sum "$src/paper.tex" "$src/paper.pdf"
exec 9<&-
```

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) | `f83b20c98037a653c7aec6e34ed66d21c88a44d62123ea03e4ff52d462f879bd` |
| [paper.pdf](paper.pdf) | `aef10a170ffe161d26f7e33cfa1be516b2faa662d8e35e93fa7b0b5452d5ae92` |

## Citation

```bibtex
@misc{mathproofs2026hassestarforest,
  author = {{Math Proofs project}},
  title = {Counting Linear Extensions near Hasse Star Forests: the Volume Step},
  year = {2026},
  note = {Preprint, 19 December 2026, math-proofs PR \#194},
  url = {https://github.com/derekblair/math-proofs/pull/194}
}
```
