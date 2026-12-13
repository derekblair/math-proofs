import MathProofs.C8StrongClique.C8MatchingFiveAtlasCore
import MathProofs.C8StrongClique.C8MatchingFiveAtlasSeed0
import MathProofs.C8StrongClique.C8MatchingFiveAtlasSeeds1To3
import MathProofs.C8StrongClique.C8MatchingFiveAtlasSeeds4To10
import MathProofs.C8StrongClique.C8MatchingFiveAtlasSeeds11To17

namespace C8Skeleton

theorem support5_certificates (i : Fin bank5.length) :
    Certifies supportBank5 bank5[i.val]! (missingEdges bank5[i.val]!) :=
  choose_five_bank_certificate supportBank5
    support5ShardedCase0
    support5ShardedCase1
    support5ShardedCase2
    support5ShardedCase3
    support5ShardedCase4
    support5ShardedCase5
    support5ShardedCase6
    support5ShardedCase7
    support5ShardedCase8
    support5ShardedCase9
    support5ShardedCase10
    support5ShardedCase11
    support5ShardedCase12
    support5ShardedCase13
    support5ShardedCase14
    support5ShardedCase15
    support5ShardedCase16
    support5ShardedCase17
    support5ShardedCase18
    i

theorem normalized_support5 {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 10)
    (spokeH : ∀ j, j < 5 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < supportBank5.length ∧ ∃ c : Fin 10 ↪ V,
      (∀ a b : Fin 10, adj supportBank5[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 5, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 10 ∧ x = spoke j) :=
  normalized_support5_of_certificates G H spoke supportBank5 support5_certificates
    inj spokeH sub strong free

end C8Skeleton
