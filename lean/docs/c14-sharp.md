# The C₁₄-free strong-clique maximum

[Paper](../../preprints/c14-sharp/paper.pdf) · [Verification](../../VERIFY-190.md) · [Lean entry point](../MathProofs/C14Sharp.lean) · [Audit](../C14SharpAudit.lean)

```lean
import MathProofs.C14Sharp

example (Δ : ℕ) (lo : 34 ≤ Δ) :
    IsGreatest (C14Sharp.sizes Δ) (13 * Δ - 78) :=
  C14Sharp.sharp_from_34 Δ lo
```

[Main.lean](../MathProofs/C14Sharp/Main.lean) proves the stronger `C14Sharp.sharp` under `26 ≤ Δ`. The displayed statement follows by transitivity from 26 ≤ 34 ≤ Δ. The two parts of `IsGreatest` are a graph realizing the claimed value and an upper bound for every realized value.

## Definitions and quantifiers

[Statement.lean](../MathProofs/C14Sharp/Statement.lean) defines `sizes Δ` as the set of natural numbers attained by finite sets `F` of unordered edges in finite simple hosts of any order. The cap bounds every vertex degree. The closed walk excluded by `Walk.IsCycle` and `length = 14` may have chords. The set can omit edges of its host.

`Strong G F` tests all endpoint representations of two members of `F`. They share an endpoint or some endpoint of each is joined in `G`. The equivalence `strong_iff` uses [the distance lemma](../MathProofs/StrongCliqueMatching/Basic.lean) in both directions. Membership in `G.edgeSet` is used only to turn unordered pairs into vertices of the line graph. The [audit](../C14SharpAudit.lean) checks the cap-34 and cap-26 theorems against the expanded formula and evaluates the endpoints 26 and 34. `upper` works in any vertex universe.

## Proof map

| Paper | Lean proof |
|---|---|
| §2. Equality | [Witness](../MathProofs/C14Sharp/Witness.lean) uses `Fin 13 ⊕ (Fin 13 × Fin r)`. Neighbor sets give core degree $12+r$ and leaf degree one. Summing degrees gives $78+13r$ edges exactly. An embedding of the fourteen-cycle would map every vertex into the core and inject fourteen elements into thirteen. `attains` takes $r=\Delta-12$ for $\Delta\ge12$ independently of the upper bound. |
| §3. Selected graph | [Definitions](../MathProofs/StrongCliqueBound/KGen/Defs.lean) form the spanning graph on exactly the selected edges. [Cho–Choi–Kim–Park](../MathProofs/StrongCliqueMatching/Main.lean) bounds its ordinary matching number. [Tutte–Berge](../MathProofs/StrongCliqueBound/KGen/TutteBerge.lean) and [the combined bound](../MathProofs/StrongCliqueBound/KGen/UnifiedAccounting.lean) give $N+T\le13$. |
| §3. Many matching edges outside $U$ | [Woodall](../MathProofs/StrongCliqueBound/KGLow/Woodall_Thm4.lean) proves the cycle-density estimate. [Clique padding](../MathProofs/StrongCliqueBound/KGLow/CliquePaddedWoodall.lean) extends it to smaller components. [LargeT_CPW](../MathProofs/StrongCliqueBound/KGLow/LargeT_CPW.lean) sums the estimates for $T\ge6$. |
| §4. Few matching edges outside $U$ | [The edge count](../MathProofs/StrongCliqueBound/KGLow/No3T_Accounting.lean) bounds the missing pairs in a subset of $U$. [Staircase_Refute](../MathProofs/StrongCliqueBound/KGLow/Staircase_Refute.lean) chooses a longest valid prefix in decreasing exterior degree order. [The failed test](../MathProofs/StrongCliqueBound/KGLow/Staircase_Case2Lower.lean) and [arithmetic](../MathProofs/StrongCliqueBound/KGLow/Staircase_Arith.lean) give the strict inequality for the weighted average. The paper combines the general cases at $k=7$, where the four tests are 7, 9, 11 and 12. |
| §5. Weight exactly fourteen | [Averaging](../MathProofs/StrongCliqueBound/KGen/HamAvg.lean) and [interpolation](../MathProofs/StrongCliqueBound/KGen/CycleInterp_Main.lean) supply the required [simple weighted cycle](../MathProofs/StrongCliqueBound/KGLow/Staircase_Ham.lean). [Common neighbors](../MathProofs/StrongCliqueBound/KGLow/Step5Bipartite_Sharp.lean) allow the [subdivision](../MathProofs/StrongCliqueBound/KGLow/Staircase_Realize.lean) to use distinct vertices outside $U$. |
| §1. Specialization | [KGLow.Main](../MathProofs/StrongCliqueBound/KGLow/Main.lean) supplies the proved Woodall theorem to [the parametric result](../MathProofs/StrongCliqueBound/KGLow/Main_Parametric.lean). The theorem `c2kfree_strongClique_le_4k_sub_2` at $k=7$ has $4k-2=26$ and $(2k-1)(\Delta-k+1)=13\Delta-78$ in the stated range. |

## Source and scope

The [original degree-34 argument](../../research/dossiers/c14-strong-clique/README.md) used paper and an exact computer search. The upper proof here specializes [the general proof](../../research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/proof/PROOF_R1.md) from [#226](https://github.com/derekblair/math-proofs/pull/226), building on [#220](https://github.com/derekblair/math-proofs/pull/220). It reuses unchanged the seven `KGen` and 32 `KGLow` files ported for [the C₁₂ result](c12-sharp.md), together with the repository's [#153 matching modules](strong-clique-matching.md). The C₁₄ modules add only the statement, the witness and the specialization at $k=7$.

The search program, its logs and the Lean 4.34.1 witness in the dossier supply no premise. The project-pin witness proves the exact degree and edge counts. No small-cap modules accompany this result. The optimum at caps 0–25 and the least possible threshold are outside the proved statements.
