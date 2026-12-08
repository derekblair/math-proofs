import Haar319OwnerMaps
import Haar319OwnerPrefix
import Haar319DirectFrontier

namespace Haar319Row

theorem atPrefix_append (s : Bool × Row7) (prev index : Nat) (a b : List Bool) :
    atPrefix s prev index (a ++ b) =
      let n := atPrefix s prev index a
      atPrefix n.1 n.2.1 n.2.2 b := by
  induction a generalizing s prev index with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, atPrefix, ih]

/-- One shard proposition, always over the same complete imported owner maps. -/
def OwnerShard (c : Nat) (bits : List Bool) (k : Nat) : Prop :=
  let n := atPrefix (directPort directInit c) c c bits
  directTree fullShift fullSlot n.1 n.2.1 n.2.2 k = true

theorem ownerShard_join (c : Nat) (bits : List Bool) (k : Nat)
    (left : OwnerShard c (bits ++ [false]) k)
    (right : OwnerShard c (bits ++ [true]) k) :
    OwnerShard c bits (k+1) := by
  unfold OwnerShard at *
  rw [atPrefix_append] at left right
  simp only [atPrefix, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at left
  simp only [atPrefix, ↓reduceIte] at right
  simp only [directTree, Bool.and_eq_true]
  exact ⟨left,right⟩

theorem threeOwnerShards (h0 : OwnerShard 0 [] 21)
    (h1 : OwnerShard 1 [] 21) (h2 : OwnerShard 2 [] 21) :
    check fullShift fullSlot (List.range M) = true := by
  apply fullDirectTree_implies
  intro c hc
  have h : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

#print axioms ownerShard_join
#print axioms threeOwnerShards
end Haar319Row
