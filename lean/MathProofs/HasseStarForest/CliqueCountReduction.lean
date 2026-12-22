import MathProofs.HasseStarForest.CliqueNetworkScale
import MathProofs.HasseStarForest.McliqueOfCliques

/-!
# The reduction from counting `k`-cliques

Assembled: for a simple graph `H` and `k ≥ 2`, the `k`-partite graph `PartiteClique.ofSimpleGraph H k`
has the explicit network of `CliqueNetworkRadix`; by `CliqueNetworkReconstruction` the number of
its multicolored cliques is the Chinese remainder lift of the decoded numbers of linear
extensions of the `k` query posets at `k` distinct primes above the prime bound, each at most
`2 ^ k` times it; and by `PartiteClique.mcliqueCount_ofSimpleGraph` that number is `k!` times
the number `PartiteClique.kcliqueCount H k` of `k`-cliques of `H`.  So the number of `k`-cliques of `H` is a function of the
numbers of linear extensions of the query posets of Theorem N (`cliqueCount_eq_of_oracle`).
That the queries are built, the primes found and the lift computed in `f (k) poly(N)` time is
written.
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut HasseStarForest.ChineseRemainder

/-- **The reduction determines the number of `k`-cliques.**  For every simple graph `H` and
`k ≥ 2` there are `k` distinct primes, each at most `2 ^ k` times the prime bound of the
explicit network of its `k`-partite graph, such that `k!` times the number of `k`-cliques of
`H` is the Chinese remainder lift of the decoded numbers of linear extensions of the `k` query
posets. -/
theorem cliqueCount_eq_of_oracle {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (hk : 2 ≤ k) :
    ∃ (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, p i ≤ 2 ^ k * primeBound (mkNetwork (ofSimpleGraph H k) hk)) ∧
      k.factorial * PartiteClique.kcliqueCount H k =
        crtLift p (fun i => @decoder k (ofSimpleGraph H k) (mkNetwork (ofSimpleGraph H k) hk)
          (p i) ⟨hp i⟩
          (OracleResidue.extensionCount (mkNetwork (ofSimpleGraph H k) hk).src
            (mkNetwork (ofSimpleGraph H k) hk).dst (mkNetwork (ofSimpleGraph H k) hk).d
            (mkNetwork (ofSimpleGraph H k) hk).T (p i))) hp hinj := by
  obtain ⟨p, hp, hinj, hle, hlift⟩ := mcliqueCount_eq_crtLift (ofSimpleGraph H k) hk
  exact ⟨p, hp, hinj, hle, by rw [hlift]; exact (PartiteClique.mcliqueCount_ofSimpleGraph H k).symm⟩

end HasseStarForest.CliqueNetwork
