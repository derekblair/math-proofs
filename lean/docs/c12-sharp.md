# The C₁₂-free strong-clique maximum

[Paper](../../preprints/c12-sharp/paper.pdf) · [Verification](../../VERIFY-189.md) · [Lean entry point](../MathProofs/C12Sharp.lean) · [Audit](../C12SharpAudit.lean)

```lean
import MathProofs.C12Sharp

example (Δ : ℕ) (lo : 27 ≤ Δ) :
    IsGreatest (C12Sharp.sizes Δ) (11 * Δ - 55) :=
  C12Sharp.sharp_from_27 Δ lo
```

[Main.lean](../MathProofs/C12Sharp/Main.lean) proves the stronger `C12Sharp.sharp` under `22 ≤ Δ`. The displayed statement follows by transitivity from 22 ≤ 27 ≤ Δ. The two parts of `IsGreatest` are a graph realizing the claimed value and an upper bound for every realized value.

## Definitions and quantifiers

[Statement.lean](../MathProofs/C12Sharp/Statement.lean) defines `sizes Δ` as the set of natural numbers attained by finite sets `F` of unordered edges in finite simple hosts of any order. The cap bounds every vertex degree. The closed walk excluded by `Walk.IsCycle` and `length = 12` may have chords. The set can omit edges of its host.

`Strong G F` tests all endpoint representations of two members of `F`. They share an endpoint or some endpoint of each is joined in `G`. The equivalence `strong_iff` uses [the distance lemma](../MathProofs/StrongCliqueMatching/Basic.lean) in both directions. Membership in `G.edgeSet` is used only to turn unordered pairs into vertices of the line graph. The [audit](../C12SharpAudit.lean) checks the cap-27 theorem against the expanded formula and evaluates the endpoints 22 and 27. `upper` works in any vertex universe.

## Proof map

| Paper | Lean proof |
|---|---|
| §2. Equality | [Witness](../MathProofs/C12Sharp/Witness.lean) uses `Fin 11 ⊕ (Fin 11 × Fin r)`. Neighbor sets give core degree $10+r$ and leaf degree one. Summing degrees gives $55+11r$ edges exactly. An embedding of the twelve-cycle would map every vertex into the core and inject twelve elements into eleven. `attains` takes $r=\Delta-10$ for $\Delta\ge10$ independently of the upper bound. |
| §3. Selected graph | [Definitions](../MathProofs/StrongCliqueBound/KGen/Defs.lean) form the spanning graph on exactly the selected edges. [Cho–Choi–Kim–Park](../MathProofs/StrongCliqueMatching/Main.lean) bounds its ordinary matching number. [Tutte–Berge](../MathProofs/StrongCliqueBound/KGen/TutteBerge.lean) and [the combined bound](../MathProofs/StrongCliqueBound/KGen/UnifiedAccounting.lean) give $N+T\le11$. |
| §3. Many matching edges outside $U$ | [Woodall](../MathProofs/StrongCliqueBound/KGLow/Woodall_Thm4.lean) proves the cycle-density estimate. [Clique padding](../MathProofs/StrongCliqueBound/KGLow/CliquePaddedWoodall.lean) extends it to smaller components. [LargeT_CPW](../MathProofs/StrongCliqueBound/KGLow/LargeT_CPW.lean) sums the estimates for $T\ge5$. |
| §4. Few matching edges outside $U$ | [The edge count](../MathProofs/StrongCliqueBound/KGLow/No3T_Accounting.lean) bounds the missing pairs in a subset of $U$. [Staircase_Refute](../MathProofs/StrongCliqueBound/KGLow/Staircase_Refute.lean) chooses a longest valid prefix in decreasing exterior degree order. [The failed test](../MathProofs/StrongCliqueBound/KGLow/Staircase_Case2Lower.lean) and [arithmetic](../MathProofs/StrongCliqueBound/KGLow/Staircase_Arith.lean) give the strict inequality for the weighted average. The paper combines the general cases at $k=6$. |
| §5. Weight exactly twelve | [Averaging](../MathProofs/StrongCliqueBound/KGen/HamAvg.lean) and [interpolation](../MathProofs/StrongCliqueBound/KGen/CycleInterp_Main.lean) supply the required [simple weighted cycle](../MathProofs/StrongCliqueBound/KGLow/Staircase_Ham.lean). [Common neighbors](../MathProofs/StrongCliqueBound/KGLow/Step5Bipartite_Sharp.lean) allow the [subdivision](../MathProofs/StrongCliqueBound/KGLow/Staircase_Realize.lean) to use distinct vertices outside $U$. |
| §1. Specialization | [KGLow.Main](../MathProofs/StrongCliqueBound/KGLow/Main.lean) supplies the proved Woodall theorem to [the parametric result](../MathProofs/StrongCliqueBound/KGLow/Main_Parametric.lean). The theorem `c2kfree_strongClique_le_4k_sub_2` at $k=6$ has $4k-2=22$ and $(2k-1)(\Delta-k+1)=11\Delta-55$ in the stated range. |

## Source and scope

The [original degree-27 argument](../../research/dossiers/c12-strong-clique/DEGREE27.md) used a finite search. The upper proof here specializes [the general proof](../../research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/proof/PROOF_R1.md) from [#226](https://github.com/derekblair/math-proofs/pull/226), building on [#220](https://github.com/derekblair/math-proofs/pull/220). The port retains the seven `KGen` and 32 `KGLow` files needed by the unconditional result. It replaces the internal copy of the matching proof with the repository's [#153 modules](strong-clique-matching.md), uses conventional project imports, and updates conditional and walk lemmas for the pinned Lean and Mathlib. The separate $k=4$ refinement is outside this dependency graph.

[Small](../MathProofs/C12Sharp/Small.lean) adapts the [radius-two estimate](../MathProofs/C8StrongClique/Small.lean) to edge sets, proving maxima $0,1,5$ at caps $0,1,2$. [SmallWitnesses](../MathProofs/C12Sharp/SmallWitnesses.lean) checks every table by kernel reduction, including the [degree-three graph](../MathProofs/C8StrongClique/C8SmallDegreeWitnesses.lean) and [two eleven-vertex examples](../../research/dossiers/c12-strong-clique/C12CirculantWitnesses.lean). It gives lower bounds $10,20,27,33$ at caps $3,4,5,6$. These modules are independent of the large-degree proof. The archived small-cap upper bounds at 3–5, the optimum at caps 6–21 and the least possible threshold are outside the proved statements.
