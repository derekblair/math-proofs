# The sharp strong-clique bound for every forbidden even cycle

[Paper](../../preprints/even-cycle-sharp/paper.pdf) · [Verification](../../VERIFY-192.md) · [Lean entry point](../MathProofs/EvenCycleSharp.lean) · [Audit](../EvenCycleSharpAudit.lean)

```lean
import MathProofs.EvenCycleSharp

example (k Δ : ℕ) (hk : 4 ≤ k)
    (lo : 7 * (k - 1) - max 1 ((k - 1) / 100) ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) :=
  EvenCycleSharp.sharp_hundred k Δ hk lo
```

[Main.lean](../MathProofs/EvenCycleSharp/Main.lean) proves the stronger `EvenCycleSharp.sharp` for every `k ≥ 3` from the general threshold `KGLow.threshR1 k`, which is `4k - 2` for `k ≤ 9` and `⌊22k/5⌋ - 4` for `k ≥ 10`. The displayed headline follows because that threshold is at most `6(k - 1)`, and the headline threshold is at least `6(k - 1)`. The two parts of `IsGreatest` are a graph realizing the claimed value and an upper bound for every realized value. `sharp_hundred_sub` writes the same maximum as `(2k - 1)Δ - binom(2k - 1, 2)`.

## Definitions and quantifiers

[Statement.lean](../MathProofs/EvenCycleSharp/Statement.lean) defines `sizes k Δ` as the set of natural numbers attained by finite sets `F` of unordered edges in finite simple hosts of any order. The cap bounds every vertex degree. The closed walk excluded by `Walk.IsCycle` and `length = 2 * k` may have chords. The set can omit edges of its host.

`Strong G F` tests all endpoint representations of two members of `F`. They share an endpoint or some endpoint of each is joined in `G`. The equivalence `strong_iff` uses [the distance lemma](../MathProofs/StrongCliqueMatching/Basic.lean) in both directions. Membership in `G.edgeSet` is used only to turn unordered pairs into vertices of the line graph. The [audit](../EvenCycleSharpAudit.lean) checks the headline and every other stated threshold against the expanded formula, and evaluates the endpoints `k = 4`, `Δ = 14, 20` and `k = 1001`, `Δ = 6477`. `upper` works in any vertex universe.

## Proof map

| Paper | Lean proof |
|---|---|
| §3. Equality | [Witness](../MathProofs/EvenCycleSharp/Witness.lean) uses `Fin n ⊕ (Fin n × Fin r)` with `n = 2k - 1`. Neighbor sets give core degree `n - 1 + r` and leaf degree one. Summing degrees gives `binom(n,2) + n r` edges exactly. An embedding of the `2k`-cycle would map every vertex into the core and inject `2k` elements into `2k - 1`. `attains` takes `r = Δ - (2k - 2)` for `Δ ≥ 2k - 2` independently of the upper bound. |
| §2. A matching cap and a decomposition | [Cho–Choi–Kim–Park](../MathProofs/StrongCliqueMatching/Main.lean) bounds the ordinary matching number of the selected graph by `2k - 1`. |
| §2. Many matching edges outside `U` | [Tutte–Berge](../MathProofs/StrongCliqueBound/KGen/TutteBerge.lean) gives `N + T ≤ 2k - 1`. [Woodall's theorem](../MathProofs/StrongCliqueBound/KGLow/Woodall_Thm4.lean) bounds the edges of a `C_{2k}`-free graph on at least `4k - 3` vertices by `⌊n²/4⌋`; [clique padding](../MathProofs/StrongCliqueBound/KGLow/CliquePaddedWoodall.lean) and [the combined accounting](../MathProofs/StrongCliqueBound/KGen/UnifiedAccounting.lean) handle the large-`T` branch. |
| §2. Few matching edges outside `U` | [The edge count](../MathProofs/StrongCliqueBound/KGLow/No3T_Accounting.lean), [the longest valid prefix](../MathProofs/StrongCliqueBound/KGLow/Staircase_Refute.lean), [the failed test](../MathProofs/StrongCliqueBound/KGLow/Staircase_Case2Lower.lean) and [the arithmetic](../MathProofs/StrongCliqueBound/KGLow/Staircase_Arith.lean) give the nonedge inequality in the small-`T` branch. |
| §2. A weighted cycle and its realization | [Averaging](../MathProofs/StrongCliqueBound/KGen/HamAvg.lean) and [interpolation](../MathProofs/StrongCliqueBound/KGen/CycleInterp_Main.lean) supply a [simple weighted cycle](../MathProofs/StrongCliqueBound/KGLow/Staircase_Ham.lean) of weight exactly `2k`. [Common neighbors](../MathProofs/StrongCliqueBound/KGLow/Step5Bipartite_Sharp.lean) allow the [subdivision](../MathProofs/StrongCliqueBound/KGLow/Staircase_Realize.lean) to use distinct exterior vertices. |
| §2. Threshold arithmetic and dossier cutoffs | [KGLow.Main](../MathProofs/StrongCliqueBound/KGLow/Main.lean) discharges the Woodall premise in [the parametric theorem](../MathProofs/StrongCliqueBound/KGLow/Main_Parametric.lean), giving `c2kfree_strongClique_le` at `threshR1 k`. `threshold_le_six` compares it with `6(k - 1)`. |
| §3. The selection form | [Selection](../MathProofs/EvenCycleSharp/Selection.lean) proves the additive bound for a strong selection subgraph `H ≤ G` and the additive identity for the hairy clique. |
| §4. The Lean verification | [The audit](../EvenCycleSharpAudit.lean) restates every threshold with `sizes` and `Strong` expanded and inspects every declaration of the 51 project modules. |

## Source and scope

The [original dossier](../../research/dossiers/even-cycle-strong-clique/sharp-all-large-degree/README.md) proves the headline cutoff directly by weighted path and cycle lemmas and replays it end to end in `SharpExtremalHundred.lean`. The library proof here instead specializes the [general proof](../../research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/proof/PROOF_R1.md) from [#226](https://github.com/derekblair/math-proofs/pull/226), building on [#220](https://github.com/derekblair/math-proofs/pull/220), at arbitrary `k`. It reuses unchanged the seven `KGen` and 32 `KGLow` files ported for [the C₁₂ result](c12-sharp.md), together with the repository's [#153 matching modules](strong-clique-matching.md). The even-cycle modules add only the statement, the witness, the threshold comparisons and the selection form.

The dossier's search programs, logs and written cutoffs supply no premise. The thresholds are sufficient, not proved optimal. The equality classification of extremal hosts remains a written dossier result. The case `k = 3` has a separate stronger Lean proof in the [six-cycle dossier](../../research/dossiers/c6-strong-clique/). The boundary conjecture at `Δ = 2k - 2` is false by the [one-chord family](../../preprints/even-cycle-strong-clique/paper.pdf).
