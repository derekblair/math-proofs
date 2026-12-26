# Counting linear extensions near Hasse star forests

[Paper (13 pages)](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/HasseStarForest/OracleResidue.lean) · [Volume](../../lean/MathProofs/HasseStarForest/OraclePolytope.lean) · [Stanley](../../lean/MathProofs/HasseStarForest/StanleyIdentity.lean) · [Network](../../lean/MathProofs/HasseStarForest/CliqueNetworkBijection.lean) · [Residue](../../lean/MathProofs/HasseStarForest/CliqueNetworkResidue.lean) · [Reconstruction](../../lean/MathProofs/HasseStarForest/CliqueNetworkQuerySize.lean) · [Proof map](../../lean/docs/hasse-star-forest-linear-extensions.md) · [Verification](../../VERIFY-194.md)

**Tranche 11.** The audit covers 63 modules, 2,207 declarations and 1,604 theorems. Both reductions use the trial scan and list CRT in new recovery statements. Uniform blocks admit a shuffle formula. The expanded forest expressions have degree and coefficient bounds and a field interpretation with fixed-weight witnesses. The forest volume identity and the running-time proofs remain open.

**Tranche 10.** The gap formula uses $K+1$ query anchors but still requires internal residual counts and potentially exponentially many profiles. The executable prime scan bounds candidate and divisor visits. Bit costs remain open.

**Tranche 9.** For supplied positive forward intervals, `graph_residue` and `recover` recover the extension count from multicoloured clique counts using `PrimeSearch.window`. Here the two interval modules use the namespace `HasseStarForest.IntervalGrouping`. The query Hasse graphs have elimination forests of depth at most $K+2$ and connected bags of width at most $K+1$ (`QueryDepth.depth`, `QueryDepth.query_bags`). `OrderedIntegral.ratio_grid` handles a supplied polynomial with the required degree bound. The general forest recurrence and running-time proofs remain open. See tranche 11 for current counts.

A [research record](../../research/reports/2026-11-29-hasse-star-forest-hardness/README.md) writes a reduction making the exact counting of linear extensions **#W[1]-hard** under FPT Turing reductions even when a supplied set of $O(k^2)$ anchors deletes the undirected Hasse graph down to a disjoint union of stars. The written proof is not a Lean theorem. This paper records what is checked: its **analytic step**, including the volume of the order polytope and Stanley's identity, its **combinatorial half**, the network of the reduction and the bijection between its conserving subsets and the multicolored cliques, and its **reconstruction**, the explicit network of every graph with its size bounds, the prime search and the Chinese remainder lift that recovers $k!$ times the number of $k$-cliques, without hypotheses.

Items are arcs between anchors with positive sizes; the query poset has an anchor chain, one root per item with private predecessors, and padded private labels below each anchor. Fixing the anchors, the order polytope's volume times the product of the item sizes is one polynomial $F$ integrated over the ordered anchor simplex. The kernel checks, for every finite item set:

* **Theorem A.** The ordered moment of $F$ is the signed sum $\sum_S(-1)^{|S|}\prod_t\bigl(tp+(L_t(S)-T)\bigr)^{-1}$ over item subsets, with $L_t(S)$ the load across the cut behind anchor $t$.
* **Theorem B.** $K!\,p^K$ times the signed sum reduces modulo $p$ to the signed number of subsets of load $T$ on every cut, which are the conserving selections.
* **Theorem C.** The poset has $n=Kp-T+S$ labels, $v_p(n!)=K$ and $n!=p^K u$ with $u$ a unit.
* **Theorem D.** $K!\,n!$ times the ordered moment reduces to $u$ times the signed count.
* **Theorem F.** The order polytope of the query poset is compact and its volume $V$ satisfies $V\prod d=F$'s ordered moment: the padding labels, the private predecessors and the roots are integrated out by Fubini's theorem, and the anchors carry the ordered-simplex integral.
* **Theorem S (Stanley).** For every finite poset the volume of the order polytope is $e(P)/n!$: the order polytope is the union of the chambers of its linear extensions, each the ordered simplex in other coordinates, of volume $1/n!$, and two chambers meet only in a hyperplane, of volume zero.
* **Theorem E.** $K!\,(\prod d)\,e(P)$ reduces to $u$ times the signed count, and $e(P)\equiv(K!\prod d)^{-1}u\,\mathrm{signedCount}\pmod p$.
* **Theorem G.** For every network of the reduction — the serial injectors with carries, the pair nodes and the color nodes, built from a $k$-partite graph with the tags, payloads and radices of the record — a subset of items conserves if and only if it is the subset of a multicolored clique: the source item, and for every injector its real edge, its residual carry and the two candidates, and one selector per color; $4m+k+1$ items in all.
* **Theorem H.** The signed count of a network is $(-1)^{4m+k+1}$ times the number of multicolored cliques.
* **Theorem I.** The hypotheses of Theorems B, C and E hold for every network, so for every prime $p>K$ with $T+1+\sum d<p$ the number of linear extensions of the query poset is $(-1)^{4m+k+1}$ times the number of multicolored cliques times $(K!\prod d)^{-1}u\pmod p$, for a unit $u$ with $n!=p^Ku$.
* **Theorem J.** For a simple graph $H$ on $n$ vertices, the $k$-partite graph of $k$ labeled copies of its vertices, with the pairs of distinct adjacent vertices between any two copies, has exactly $k!$ times as many multicolored cliques as $H$ has $k$-cliques.
* **Theorem K.** With $S=2(k+1)(N+1)^2$ and $k\ge2$, explicit radices give a network of every $k$-partite graph with code bound $N$: at most $S^{16}$ items, every size at most $S^{38}$, total size at most $S^{54}$, $K=k^2+1$ anchors. For every simple graph on $n$ vertices there are $k$ distinct primes above the prime bound and at most $2^kS^{56}$ ($N=n$) whose query posets have fewer than $2^kS^{59}$ labels and whose numbers of linear extensions, decoded by Theorem I, determine $k!$ times the number of $k$-cliques by the Chinese remainder lift.

Every analytic step, the combinatorial half and the reconstruction are checked without hypotheses. Written only are the running time of the reduction (building the queries, finding the primes and computing the lift in FPT time), hence the #W[1]-hardness statement itself, the completeness of the normal form and the #W[P] upper bound.

The first version of this note (17 December 2026) stated Theorem E with $\sum d$ in the place of $\prod d$ and under two hypotheses, in the paper and in the Lean definition `VolumeIdentity`; each item's root integral contributes $1/d_e$, so the factor is the product. The smallest fixture has one unit item and does not distinguish the two. The correction is recorded in the verification. The version of 20 December 2026 adds Theorems G, H and I and their four modules; the version of 22 December 2026 adds Theorems J and K and their eleven modules.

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

The combinatorial half is `CliqueNetwork.conserves_iff`, `card_conserves` and `signedCount_eq`, and Theorem I is `CliqueNetwork.extensionCount_residue_zmod`:

```lean
import MathProofs.HasseStarForest.CliqueNetworkResidue

example {k : ℕ} {G : HasseStarForest.PartiteClique.PartiteGraph k}
    (net : HasseStarForest.CliqueNetwork.Network k G) :
    HasseStarForest.SignedFilter.signedCount net.src net.dst net.d net.T
      = (-1 : ℤ) ^ (4 * net.m + k + 1) * (HasseStarForest.PartiteClique.mcliqueCount G : ℤ) :=
  HasseStarForest.CliqueNetwork.signedCount_eq net

example {k : ℕ} {G : HasseStarForest.PartiteClique.PartiteGraph k}
    (net : HasseStarForest.CliqueNetwork.Network k G) {p : ℕ} [Fact p.Prime]
    (hU : 1 ≤ net.U) (hKp : 1 + 2 * net.m + k < p)
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    ∃ u : ℕ,
      (Fintype.card (IntervalStarOracleSize.Oracle p net.T net.dst net.d)).factorial
        = p ^ (1 + 2 * net.m + k) * u ∧
      ((u : ℕ) : ZMod p) ≠ 0 ∧
      ((HasseStarForest.OracleResidue.extensionCount net.src net.dst net.d net.T p : ℕ) : ZMod p)
        = (((Nat.factorial (1 + 2 * net.m + k) * (∏ e, net.d e) : ℕ) : ZMod p))⁻¹ *
            ((u : ℕ) : ZMod p) *
            ((((-1 : ℤ) ^ (4 * net.m + k + 1) *
              (HasseStarForest.PartiteClique.mcliqueCount G : ℤ) : ℤ) : ZMod p)) :=
  HasseStarForest.CliqueNetwork.extensionCount_residue_zmod net hU hKp hp
```

Theorem J is `PartiteClique.mcliqueCount_ofSimpleGraph` and Theorem K is `CliqueNetwork.cliqueCount_reduction`, with the size bounds `mkNetwork_card_le_poly`, `mkNetwork_d_le_poly` and `mkNetwork_sum_d_le_poly`:

```lean
import MathProofs.HasseStarForest.CliqueNetworkQuerySize

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (k : ℕ) :
    HasseStarForest.PartiteClique.mcliqueCount (HasseStarForest.PartiteClique.ofSimpleGraph H k)
      = k.factorial * HasseStarForest.PartiteClique.kcliqueCount H k :=
  HasseStarForest.PartiteClique.mcliqueCount_ofSimpleGraph H k

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, HasseStarForest.CliqueNetwork.primeBound
        (HasseStarForest.CliqueNetwork.mkNetwork
          (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk) < p i) ∧
      (∀ i, p i ≤ 2 ^ k * (HasseStarForest.CliqueNetwork.scale k (Fintype.card V)) ^ 56) ∧
      1 + 2 * (HasseStarForest.CliqueNetwork.mkNetwork
        (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).m + k = k ^ 2 + 1 ∧
      (∀ i, HasseStarForest.CliqueNetwork.oracleSize
        (HasseStarForest.CliqueNetwork.mkNetwork
          (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk) (p i) <
        2 ^ k * (HasseStarForest.CliqueNetwork.scale k (Fintype.card V)) ^ 59) ∧
      k.factorial * HasseStarForest.PartiteClique.kcliqueCount H k =
        HasseStarForest.ChineseRemainder.crtLift p (fun i =>
          @HasseStarForest.CliqueNetwork.decoder k (HasseStarForest.PartiteClique.ofSimpleGraph H k)
            (HasseStarForest.CliqueNetwork.mkNetwork
              (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk) (p i) ⟨hp i⟩
            (HasseStarForest.OracleResidue.extensionCount
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).src
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).dst
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).d
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).T (p i))) hp hinj :=
  HasseStarForest.CliqueNetwork.cliqueCount_reduction H hk
```

## Rebuilding the paper

The diagram is drawn with raw PDF operators inside the TeX source. The paper is LaTeX with Latin Modern fonts, built here with Tectonic 0.17.0 in untrusted mode from a local copy of its file bundle. Two fresh builds with a fixed timestamp produced identical fourteen-page PDFs, also identical to the committed file. From this directory, let `S` be a fresh absolute scratch directory on the project volume, `T` the Tectonic executable and `C` a cached bundle directory for `TECTONIC_CACHE_DIR`.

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
| [paper.tex](paper.tex) | `b648e4f6addb1602c85124192813cc5e8219f634cd2b381134ca8571432280a0` |
| [paper.pdf](paper.pdf) | `99730517e2a76255cf9a7a1952841ec6645daf0981164f890267960221b475a2` |

## Citation

```bibtex
@misc{mathproofs2026hassestarforest,
  author = {{Math Proofs project}},
  title = {Counting Linear Extensions near Hasse Star Forests: the Analytic Step, the Network and the Reconstruction, Checked in Lean},
  year = {2026},
  note = {Preprint, 22 December 2026, math-proofs PR \#194},
  url = {https://github.com/derekblair/math-proofs/pull/194}
}
```
