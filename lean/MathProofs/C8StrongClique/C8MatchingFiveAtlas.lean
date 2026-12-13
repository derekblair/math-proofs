import MathProofs.C8StrongClique.Normalization
import MathProofs.C8StrongClique.C8MatchingFiveAtlasSeed0
import MathProofs.C8StrongClique.C8MatchingFiveAtlasSeeds1To3
import MathProofs.C8StrongClique.C8MatchingFiveAtlasSeeds4To10
import MathProofs.C8StrongClique.C8MatchingFiveAtlasSeeds11To17

namespace C8Skeleton

theorem support5_certificates (i : Fin bank5.length) :
    Certifies supportBank5 bank5[i.val]! (missingEdges bank5[i.val]!) := by
  change Fin 19 at i
  fin_cases i
  · exact support5ShardedCase0
  · exact support5ShardedCase1
  · exact support5ShardedCase2
  · exact support5ShardedCase3
  · exact support5ShardedCase4
  · exact support5ShardedCase5
  · exact support5ShardedCase6
  · exact support5ShardedCase7
  · exact support5ShardedCase8
  · exact support5ShardedCase9
  · exact support5ShardedCase10
  · exact support5ShardedCase11
  · exact support5ShardedCase12
  · exact support5ShardedCase13
  · exact support5ShardedCase14
  · exact support5ShardedCase15
  · exact support5ShardedCase16
  · exact support5ShardedCase17
  · exact support5ShardedCase18

theorem normalized_support5 {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 10)
    (spokeH : ∀ j, j < 5 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < supportBank5.length ∧ ∃ c : Fin 10 ↪ V,
      (∀ a b : Fin 10, adj supportBank5[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 5, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) :=
  normalized_support5_of_certificates G H spoke supportBank5 support5_certificates
    inj spokeH sub strong free

end C8Skeleton
