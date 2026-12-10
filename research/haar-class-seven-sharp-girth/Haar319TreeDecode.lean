import Haar319Tree

namespace Haar319Row

def bitsOf (code : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => (code / 2^k % 2 == 1) :: bitsOf code k

theorem bitsOf_length (code k : Nat) : (bitsOf code k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bitsOf, ih]

private theorem bit_value (x : Nat) : (x % 2 == 1).toNat = x % 2 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h|h <;> simp [h]

/-- The tree leaf semantics agree with the literal decoder and its binary index. -/
theorem followBits_exact (code k : Nat) (s : RowState) (prev i : Nat) :
    followBits s prev i (bitsOf code k) =
      ((extraPorts code prev k).foldl applyPort s, 2^k*i + code % 2^k) := by
  induction k generalizing s prev i with
  | zero => simp [bitsOf, followBits, extraPorts, Nat.mod_one]
  | succ k ih =>
    simp only [bitsOf, followBits, bit_value, nextPort, extraPorts, List.foldl_cons]
    rw [ih, Nat.pow_succ, Nat.mod_mul]
    simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

def initState : RowState := (true, Array.replicate 7 0)

def fullTreeCheck (shift whereAt : Nat → Nat) : Bool :=
  (List.range 3).all (fun c =>
    treeCheck shift whereAt (applyPort initState c) c c 21)

/-- Passing all three root subtrees suffices for the original full owner
check; its established injectivity theorem therefore applies unchanged. -/
theorem fullTreeCheck_implies_check (shift whereAt : Nat → Nat)
    (h : fullTreeCheck shift whereAt = true) :
    check shift whereAt (List.range M) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  change i < 6291456 at hi'
  let c := i / 2^21
  have hc : c < 3 := by
    change i / 2097152 < 3
    omega
  have ht := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  have ht' : treeCheck shift whereAt (applyPort initState c) c c (bitsOf i 21).length = true := by
    rw [bitsOf_length]
    exact ht
  have H := treeCheck_sound shift whereAt (applyPort initState c) c c (bitsOf i 21) ht'
  rw [followBits_exact] at H
  change owner shift whereAt
    (key ((extraPorts i c 21).foldl applyPort (applyPort initState c)).2) =
      2^21*c + i % 2^21 at H
  have idx : 2^21*c + i % 2^21 = i := Nat.div_add_mod i (2^21)
  rw [idx] at H
  apply beq_iff_eq.mpr
  exact H

#print axioms followBits_exact
#print axioms fullTreeCheck_implies_check
end Haar319Row
