# Strong cliques without a six-cycle

[Paper](../../preprints/c6-sharp/paper.pdf) · [Lean entry point](../MathProofs/C6Sharp.lean) · [Verification](../../VERIFY-177.md) · [Research statement](../../research/dossiers/c6-strong-clique/README.md)

For every natural degree cap Δ ≥ 5 the greatest possible size of a strong clique in a finite simple graph without a six-cycle is **5Δ − 10**. The host graph can have any finite order.

```lean
import MathProofs.C6Sharp

example (Δ : ℕ) (lo : 5 ≤ Δ) :
    IsGreatest (C6Sharp.sizes Δ) (5 * Δ - 10) :=
  C6Sharp.sharp Δ lo
```

## Interface

[Main](../MathProofs/C6Sharp/Main.lean) quantifies over a finite vertex type, a simple graph `G`, and an arbitrary `F : Finset (Sym2 V)` with `F ⊆ G.edgeFinset`. Each element is an unordered pair. Membership in the edge set excludes loops. The type class arguments supply finite enumeration and decidable equality and adjacency. They impose no graph restriction.

- `C6Sharp.Strong G F` checks all ways to share an endpoint and all four possible cross edges in `G`. An ambient edge may witness the condition even if it was omitted from `F`.
- `C6Sharp.upper` takes a bound on every ambient degree and excludes a closed walk with `IsCycle` and length six. Extra chords are allowed on a forbidden cycle. The proof forms a spanning graph with precisely the selected edges, then applies `C6Skeleton.strong_clique_c6_upper`.
- `C6Sharp.sharp` proves both membership and upper boundedness at the same cap. In [Witness](../MathProofs/C6Sharp/Witness.lean) the host has five core vertices and Δ − 4 private leaves per core. All edges are selected. The core and spokes give the lower bound and the universal upper bound gives equality.

## Proof map

| Paper | Modules | What is checked |
| --- | --- | --- |
| §2 | [Matching](../MathProofs/C6Sharp/Matching.lean) | A largest matching in the selected graph covers all selected edges by its endpoints. Two opposite endpoints cannot have distinct exterior neighbors in that graph. The first estimate is `mΔ + m + choose(m,2)`. |
| §§2–3 | [Scaffolds](../MathProofs/C6Sharp/Scaffolds.lean) · [Core](../MathProofs/C6Sharp/Core.lean) | Every two matched edges have an ambient bridge. Six matched edges force a cycle. Five force a complete core covering the selection. Counting ambient incidences deducts ten even when some core edges are unselected. |
| §3 | [Charts](../MathProofs/C6Sharp/Charts.lean) | `C6Skeleton.normalized_support3` and `normalized_support4` transport the matched pairs and **all** ambient adjacencies among endpoints to one of 30 or 15 charts. |
| §4 | [Contacts](../MathProofs/C6Sharp/Contacts.lean) · [Stocks](../MathProofs/C6Sharp/Stocks.lean) | Enumerate possible exterior neighborhoods, exclude four-edge paths between contacts, and apply a bound for each pair using its remaining degrees and the common-neighbor case. |
| §4 | [Regular](../MathProofs/C6Sharp/Regular.lean) | Certificates for path exclusions and 308 direct inequalities are checked by `decide +kernel`. |
| §5 | [Incidence](../MathProofs/C6Sharp/Incidence.lean) · [Charging](../MathProofs/C6Sharp/Charging.lean) · [Exceptions](../MathProofs/C6Sharp/Exceptions.lean) | For chart 29 at caps 5 and 6 charge the one deficient set at most once. At cap 5 on four pairs use charts 0, 1, 2, 4 and 6. Presence of one contact set can force others absent. Each branch ends with a degree or weight bound. |
| §§2–5 | [Upper](../MathProofs/C6Sharp/Upper.lean) | Apply the certificates at caps 5–7 for three pairs and 5–19 for four pairs. The first estimate handles larger caps and matching sizes at most two. Five pairs use the core argument. |

The paper also gives an alternative small check for the five four-pair cases by testing compatible subfamilies. Lean only needs coverage of all realizable inputs and the stated upper bound. The auxiliary enumeration statistics and the results on lower caps in the dossier are outside the maximum theorem. No external program supplies a proof premise.
