import Haar319RowPilot

namespace Haar319Row
abbrev RowState := Bool × Row

def applyPort (s : RowState) (c : Nat) : RowState :=
  (!s.1, rowMove s.1 c s.2)

def nextPort (prev bit : Nat) : Nat := (prev + 1 + bit) % 3

/-- Prefix-sharing replay. Later bits extend the path index in binary.
The row at an interior tree node is shared by the two descendants. -/
def treeCheck (shift whereAt : Nat → Nat) (s : RowState) (prev index : Nat) : Nat → Bool
  | 0 => owner shift whereAt (key s.2) == index
  | k+1 =>
    let c0 := nextPort prev 0
    let c1 := nextPort prev 1
    treeCheck shift whereAt (applyPort s c0) c0 (2*index) k &&
      treeCheck shift whereAt (applyPort s c1) c1 (2*index+1) k

def followBits (s : RowState) (prev index : Nat) : List Bool → RowState × Nat
  | [] => (s,index)
  | bit :: rest =>
    let c := nextPort prev bit.toNat
    followBits (applyPort s c) c (2*index+bit.toNat) rest

/-- A passed subtree check gives the same owner inverse for every bit path
at that depth. It does not assume anything about untrusted table values. -/
theorem treeCheck_sound (shift whereAt : Nat → Nat) (s : RowState) (prev index : Nat)
    (bits : List Bool) (h : treeCheck shift whereAt s prev index bits.length = true) :
    owner shift whereAt (key (followBits s prev index bits).1.2) =
      (followBits s prev index bits).2 := by
  induction bits generalizing s prev index with
  | nil => simpa [treeCheck, followBits] using (beq_iff_eq.mp h)
  | cons b rest ih =>
    change (treeCheck shift whereAt (applyPort s (nextPort prev 0)) (nextPort prev 0)
        (2*index) rest.length &&
      treeCheck shift whereAt (applyPort s (nextPort prev 1)) (nextPort prev 1)
        (2*index+1) rest.length) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨h0,h1⟩
    cases b
    · simpa [followBits] using ih _ _ _ h0
    · simpa [followBits] using ih _ _ _ h1

theorem treeCheck_separates_index (shift whereAt : Nat → Nat) (s t : RowState)
    (prevA idxA prevB idxB : Nat) (a b : List Bool)
    (ha : treeCheck shift whereAt s prevA idxA a.length = true)
    (hb : treeCheck shift whereAt t prevB idxB b.length = true)
    (e : key (followBits s prevA idxA a).1.2 = key (followBits t prevB idxB b).1.2) :
    (followBits s prevA idxA a).2 = (followBits t prevB idxB b).2 := by
  rw [← treeCheck_sound shift whereAt s prevA idxA a ha,
    ← treeCheck_sound shift whereAt t prevB idxB b hb, e]

#print axioms treeCheck_sound
#print axioms treeCheck_separates_index
end Haar319Row
