import Haar319SelectedTree
import Haar319OwnerJoin

namespace Haar319Row

def selectPrefix (s : ChargedRow) (prev index : Nat) : List Bool → ChargedRow × Nat × Nat
  | [] => (s,prev,index)
  | x::xs =>
    let c := nextPort prev x.toNat
    selectPrefix (chargedPort s c) c (2*index+x.toNat) xs

theorem selectPrefix_append (s : ChargedRow) (p i : Nat) (a b : List Bool) :
    selectPrefix s p i (a ++ b) = let n := selectPrefix s p i a
      selectPrefix n.1 n.2.1 n.2.2 b := by
  induction a generalizing s p i with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, selectPrefix, ih]

theorem selectPrefix_proj (s : ChargedRow) (p i : Nat) (a : List Bool) :
    let n := selectPrefix s p i a
    (n.1.state,n.2.1,n.2.2) = atPrefix s.state p i a := by
  induction a generalizing s p i with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simpa [selectPrefix, atPrefix, chargedPort] using
        ih (chargedPort s (nextPort p 0)) (nextPort p 0) (2*i)
    · simpa [selectPrefix, atPrefix, chargedPort] using
        ih (chargedPort s (nextPort p 1)) (nextPort p 1) (2*i+1)

def SelectedShard (c : Nat) (bits : List Bool) (k : Nat) : Prop :=
  let n := selectPrefix (chargedPort chargedInit c) c c bits
  selectedDirect fullShift fullSlot n.1 n.2.1 n.2.2 k = true

theorem selectedShard_join (c : Nat) (bits : List Bool) (k : Nat)
    (left : SelectedShard c (bits ++ [false]) k)
    (right : SelectedShard c (bits ++ [true]) k) :
    SelectedShard c bits (k+1) := by
  unfold SelectedShard at *
  rw [selectPrefix_append] at left right
  simp only [selectPrefix, Bool.toNat_false, Nat.add_zero] at left
  simp only [selectPrefix, Bool.toNat_true] at right
  simp only [selectedDirect,Bool.and_eq_true]
  exact ⟨left,right⟩

theorem threeSelectedShards (a : SelectedShard 0 [] 21)
    (b : SelectedShard 1 [] 21) (c : SelectedShard 2 [] 21) :
    selectedCheck fullShift fullSlot (List.range M) = true := by
  apply full_selectedDirect_implies
  intro p hp
  have hh : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hh with rfl | rfl | rfl
  · exact a
  · exact b
  · exact c

#print axioms selectedShard_join
#print axioms threeSelectedShards

theorem direct_implies_selected (sh sl : Nat → Nat) (s : ChargedRow) (p i k : Nat)
    (h : directTree sh sl s.state p i k = true) : selectedDirect sh sl s p i k = true := by
  induction k generalizing s p i with
  | zero =>
    simp [directTree] at h
    simp [selectedDirect, chargedLeaf, h]
  | succ k ih =>
    simp only [directTree, Bool.and_eq_true] at h
    simp only [selectedDirect, Bool.and_eq_true]
    exact ⟨ih _ _ _ h.1, ih _ _ _ h.2⟩

theorem ownerShard_implies_selected (r : Nat) (bs : List Bool) (k : Nat)
    (h : OwnerShard r bs k) : SelectedShard r bs k := by
  unfold OwnerShard at h
  unfold SelectedShard
  apply direct_implies_selected
  have eq := selectPrefix_proj (chargedPort chargedInit r) r r bs
  change (let n := selectPrefix (chargedPort chargedInit r) r r bs
    (n.1.state,n.2.1,n.2.2)) = atPrefix (directPort directInit r) r r bs at eq
  exact (congrArg (fun n : (Bool × Row7) × Nat × Nat =>
    directTree fullShift fullSlot n.1 n.2.1 n.2.2 k = true) eq).mpr h

#print axioms ownerShard_implies_selected
end Haar319Row
