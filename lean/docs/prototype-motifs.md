# Exact motif counts near neighborhood prototypes

[Theorem](../MathProofs/PrototypeMotifs/Headline.lean) · [Family import](../MathProofs/PrototypeMotifs.lean) · [Paper](../../preprints/prototype-motifs/paper.pdf) · [TeX](../../preprints/prototype-motifs/paper.tex) · [Verification](../../VERIFY-173.md) · [Research statement](../../research/prototype-residual-fixed-motifs/PROOF.md)

## Input and result

A finite vertex type with ordered labels represents the host. `Host.adj` gives a finite neighbor set at each vertex. `rev` enforces symmetry and `cross` enforces opposite shores, hence looplessness. `Host.volume_eq` shows that the input has $N+2m$ vertex and neighbor entries. A `Pattern p` gives a symmetric Boolean adjacency matrix on `Fin p` with false diagonal. The algorithm allows all such patterns, in particular every finite simple bipartite one. The value `ind = true` asks for induced copies.

```lean
import MathProofs.PrototypeMotifs

open PrototypeMotifs

example {V : Type} [LinearOrder V] [Fintype V] (G : Host V)
    {k r w p : ℕ} (P : Pattern p) (ind : Bool)
    (h : ∃ b C, ((G.shore b).image C).card ≤ k ∧
      (∀ x ∈ G.shore b, (delta (G.adj x) (C x)).card ≤ r) ∧
      Width (G.errors b C) (w+1)) :
    G.count k r w P ind = copies P G ind ∧
    G.bitWork k r w P ind ≤
      (Fintype.card V + 2*G.edges + 1) * (Nat.log 2 (Fintype.card V)+3)^5 *
        Host.coeff k r w p := by
  obtain ⟨b,C,l,a,t⟩ := h
  have e := G.exact_count (k := k) (r := r) (w := w) ⟨b,C,l,a,t⟩ P ind
  exact ⟨e.answer,e.time⟩
```

The hypothesis supplies a fact about the graph to the proof. Neither `Host.count` nor its indexed record schedule takes a witness. The algorithm uses the first trial that passes its representative and forward-list tests. The only cross-trial assumption is that at least one shore has a witness. `Host.trial` proves exact labelled counting on *any* passing trial.

`Width A b` means the graph joining distinct elements appearing together in some `A x` has a tree decomposition with bags of size at most $b$. The formal tree records ancestors and depths. Every finite rooted tree gives these data, and ancestors of a node form a chain. The highest occurrence and path fields say exactly that the bags containing a given vertex form a nonempty subtree. For true rows `C` the error lists are empty on the opposite shore. In the pair graph one may keep the row vertices as isolates by adding singleton leaves. The bound is $w+1$, including the case $w=0$. Allowing arbitrary binary sets for `C` includes the original opposite-shore prototypes.

## Reading the proof

| Step | Modules and key declarations |
| --- | --- |
| Recover representatives | [Distance](../MathProofs/PrototypeMotifs/Distance.lean) proves `exception` by deleting differences until all nearby centers agree outside one common set. [Recovery](../MathProofs/PrototypeMotifs/Recovery.lean) verifies the capped greedy scan and assignment. [Promise](../MathProofs/PrototypeMotifs/Promise.lean) proves `Witness.recovered` with allowance $4r(k-1)+kr$ and `Promise.passes`. |
| Obtain forward lists | [Layout](../MathProofs/PrototypeMotifs/Layout.lean) proves clique containment and bag enlargement. [Leaves](../MathProofs/PrototypeMotifs/Leaves.lean) attaches each row at its error clique. [Peel](../MathProofs/PrototypeMotifs/Peel.lean) proves halving, termination and `small`. [Spread](../MathProofs/PrototypeMotifs/Spread.lean) bounds bag sizes and preserves connected occurrences under one step of field composition. |
| Express the pattern | [Products](../MathProofs/PrototypeMotifs/Products.lean) controls distribution. [Direction](../MathProofs/PrototypeMotifs/Direction.lean) recovers an entry with the correct signed correction. [Pattern](../MathProofs/PrototypeMotifs/Pattern.lean) proves `query_val` and `query_short`. Roles range over the entire host, including isolated roles. |
| Eliminate a variable | [Gates](../MathProofs/PrototypeMotifs/Gates.lean) separates a product into unary weights, equality tests and a remainder. [Ports](../MathProofs/PrototypeMotifs/Ports.lean) proves `recover_key`. [Buckets](../MathProofs/PrototypeMotifs/Buckets.lean) proves `compile_eq` for one grouped sum. [Step](../MathProofs/PrototypeMotifs/Step.lean) bounds lengths, branches and weights. [Eliminate](../MathProofs/PrototypeMotifs/Eliminate.lean) proves `run_eq` by induction. |
| Forget role labels | [Copies](../MathProofs/PrototypeMotifs/Copies.lean) proves `orbit_count` by counting the fibers of the orbit map. [Counter](../MathProofs/PrototypeMotifs/Counter.lean) performs exact division. Distinct subgraphs with the same vertices are retained in ordinary mode. |
| Count records | [Scans](../MathProofs/PrototypeMotifs/Scans.lean) charges both raw passes and difference extraction. [Index](../MathProofs/PrototypeMotifs/Index.lean) identifies the sparse pair stream and the single-key grouping, including degree tests on unsuccessful trials. [Execution](../MathProofs/PrototypeMotifs/Execution.lean) charges both trials and the recursive table visits for the selected query. |
| Bound bits | [Magnitudes](../MathProofs/PrototypeMotifs/Magnitudes.lean) bounds partial products and sums. [Arithmetic](../MathProofs/PrototypeMotifs/Arithmetic.lean) proves `safe_run` throughout the recursion. [Bits](../MathProofs/PrototypeMotifs/Bits.lean) covers addresses and exact division and gives `fast`. [Headline](../MathProofs/PrototypeMotifs/Headline.lean) packages `Host.exact_count`. |

## Cost model

`Certificate.time` bounds `records * bits^4` by $(N+2m+1)(\lfloor\log_2\max(1,N)\rfloor+3)^5$ times `Host.coeff k r w p`. All recurrences in this coefficient are independent of the input graph. The constants grow rapidly with the parameters.

The finite sums and functions are extensional descriptions of indexed tables. In particular `group_bin` expresses all buckets as the fibers of a single map from host labels. Evaluating the displayed sum separately at each key would lose the bound. Section 6 explains the deterministic sorted-list, trie and integer operations that realize the charge. The Lean theorem measures this indexed schedule. It makes no claim about evaluation by Lean's compiler, a hardware implementation or a concrete wall clock. The bounded-expansion extension in the research notes is separate.
