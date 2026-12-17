# The C₁₆-free strong-clique maximum

[Paper](../../preprints/c16-sharp/paper.pdf) · [Verification](../../VERIFY-193.md) · [Lean entry point](../MathProofs/C16Sharp.lean) · [Audit](../C16SharpAudit.lean)

```lean
import MathProofs.C16Sharp

example (Δ : ℕ) (lo : 42 ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes 8 Δ) (15 * Δ - 105) :=
  C16Sharp.sharp_from_42 Δ lo
```

[C16Sharp.lean](../MathProofs/C16Sharp.lean) derives the headline of PR #193 from the general even-cycle theorem [EvenCycleSharp.sharp](even-cycle-sharp.md) at `k = 8`, and proves the stronger `C16Sharp.sharp` under `30 ≤ Δ`. The displayed statement follows since `42 ≥ 30`. The two parts of `IsGreatest` are a graph realizing the claimed value and an upper bound for every realized value. The family adds no definition and no witness of its own: it is the general family at one value of `k`.

## Definitions and quantifiers

The statement is written in the general family's terms. [Statement](../MathProofs/EvenCycleSharp/Statement.lean) defines `EvenCycleSharp.sizes k Δ` as the set of natural numbers attained by finite sets `F` of unordered edges in finite simple hosts of any order, with the cap bounding every vertex degree, no `Walk.IsCycle` of length `2 * k`, and `Strong G F` holding. At `k = 8` the excluded closed walk has length sixteen and may have chords. The set can omit edges of its host.

The module adds three facts and two theorems. `threshR1_eight` evaluates the general threshold to `KGLow.threshR1 8 = 30`. `value` proves `(2 * 8 - 1) * (Δ - 8 + 1) = 15 * Δ - 105` for `8 ≤ Δ`; in natural-number subtraction this is false at `Δ = 7`, so the hypothesis is needed. `upper` states the bound alone in any finite vertex universe from `30 ≤ Δ`, and `attains` states `15 * Δ - 105 ∈ EvenCycleSharp.sizes 8 Δ` from `14 ≤ Δ`. The [audit](../C16SharpAudit.lean) restates both theorems with `sizes` and `Strong` expanded, restates the upper bound alone with the endpoint condition written out, and evaluates `f(8) = 30`, `M(42) = 525`, `M(30) = 345` and `M(1000) = 14 895`.

## Proof map

| Paper | Lean proof |
|---|---|
| §2. Theorem R1 at `k = 8` | [KGLow.Main](../MathProofs/StrongCliqueBound/KGLow/Main.lean) proves `c2kfree_strongClique_le` from `KGLow.threshR1 k`; [EvenCycleSharp.upper](../MathProofs/EvenCycleSharp/Main.lean) applies it to finite strong cliques. `C16Sharp.upper` is that theorem at `k = 8` with the value rewritten by `value`. |
| §2. A matching cap and a decomposition | [Cho–Choi–Kim–Park](../MathProofs/StrongCliqueMatching/Main.lean) bounds the ordinary matching number of the selected graph by `2k - 1`; [Tutte–Berge](../MathProofs/StrongCliqueBound/KGen/TutteBerge.lean) gives `N + T ≤ 2k - 1`. |
| §2. Many matching edges outside `U` | [Woodall's theorem](../MathProofs/StrongCliqueBound/KGLow/Woodall_Thm4.lean), [clique padding](../MathProofs/StrongCliqueBound/KGLow/CliquePaddedWoodall.lean) and [the combined accounting](../MathProofs/StrongCliqueBound/KGen/UnifiedAccounting.lean) handle the large-`T` branch. |
| §2. Few matching edges outside `U` | [The edge count](../MathProofs/StrongCliqueBound/KGLow/No3T_Accounting.lean), [the longest valid prefix](../MathProofs/StrongCliqueBound/KGLow/Staircase_Refute.lean), [the failed test](../MathProofs/StrongCliqueBound/KGLow/Staircase_Case2Lower.lean) and [the arithmetic](../MathProofs/StrongCliqueBound/KGLow/Staircase_Arith.lean) give the nonedge inequality. |
| §2. A weighted cycle and its realization | [Averaging](../MathProofs/StrongCliqueBound/KGen/HamAvg.lean) and [interpolation](../MathProofs/StrongCliqueBound/KGen/CycleInterp_Main.lean) supply a [simple weighted cycle](../MathProofs/StrongCliqueBound/KGLow/Staircase_Ham.lean) of weight exactly `2k`; [common neighbors](../MathProofs/StrongCliqueBound/KGLow/Step5Bipartite_Sharp.lean) allow the [subdivision](../MathProofs/StrongCliqueBound/KGLow/Staircase_Realize.lean) to use distinct exterior vertices. |
| §2. Threshold arithmetic | `C16Sharp.threshR1_eight` is `rfl` on `KGLow.threshR1 8`; `42 ≤ Δ` implies `30 ≤ Δ` by `omega`. |
| §3. Equality | [Witness](../MathProofs/EvenCycleSharp/Witness.lean) at `n = 15`: core degree `14 + r`, leaf degree one, `binom(15, 2) + 15 * r` edges exactly, the whole edge set strong, and no cycle longer than the core. `EvenCycleSharp.attains` takes `r = Δ - 14` for `Δ ≥ 14` independently of the upper bound; `C16Sharp.attains` rewrites the value. |

## Source and scope

The [original dossier](../../research/dossiers/c16-strong-clique/README.md) proves the upper bound from cap 42 by paper and an exact computer search over weighted auxiliary graphs, and checks the hairy $K_{15}$ in a separate Lean 4.34.1 file. The dossier is kept unchanged as provenance. Its `C16HairyFifteenWitness.lean` defines the same vertex type and the same adjacency as `EvenCycleSharp.Hairy` at `n = 15`. Its search programs, logs and written cases supply no premise.

The threshold 30 is sufficient, not proved optimal. The optimum at caps 0–29 is outside the proved statements; at cap 14 the maximum exceeds $15\Delta-105$ by the [one-chord family](../../preprints/even-cycle-strong-clique/paper.pdf). The general statement and its proof are in [the even-cycle record](even-cycle-sharp.md).
