import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

namespace C8Skeleton

theorem vertex_cover_blocks_matching {V : Type} {k m : Nat}
    (core : Fin k → V) (endpoint : Fin m → Bool → V)
    (distinct : Function.Injective (fun z : Fin m × Bool => endpoint z.1 z.2))
    (covers : ∀ i : Fin m, ∃ b : Bool, ∃ j : Fin k, endpoint i b = core j) :
    m ≤ k := by
  classical
  choose side row h using covers
  have inj : Function.Injective row := by
    intro a b hh
    have E : endpoint a (side a) = endpoint b (side b) := by rw [h a, h b, hh]
    have hpair : (a, side a) = (b, side b) := distinct E
    exact congrArg Prod.fst hpair
  simpa using Fintype.card_le_of_injective row inj

theorem seven_cover_blocks_eight {V : Type}
    (core : Fin 7 → V) (endpoint : Fin 8 → Bool → V)
    (distinct : Function.Injective (fun z : Fin 8 × Bool => endpoint z.1 z.2))
    (covers : ∀ i : Fin 8, ∃ b : Bool, ∃ j : Fin 7, endpoint i b = core j) :
    False := by
  have h := vertex_cover_blocks_matching core endpoint distinct covers
  norm_num at h

end C8Skeleton

#print axioms C8Skeleton.vertex_cover_blocks_matching
#print axioms C8Skeleton.seven_cover_blocks_eight
