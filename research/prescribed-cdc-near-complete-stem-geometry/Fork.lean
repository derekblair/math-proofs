import Std

def law (x s : Nat) : Bool := x == 0 || x == s

def choices (s a b : Nat) : Nat :=
  ([1,2,3].filter fun u =>
    u != s && law a u && law b (Nat.xor s u)).length

def contraction (s a b : Nat) : Nat :=
  if a == 0 && b == 0 then 2
  else if a == 0 || b == 0 then (if s != a+b then 1 else 0)
  else if a != b && Nat.xor a b == s then 1 else 0

theorem local_exact :
    ∀ a b s : Fin 4, s ≠ 0 → choices s.val a.val b.val = contraction s.val a.val b.val := by
  decide

theorem one_sibling_union_under_one : 1993 < 2048 := by decide
#print axioms local_exact
#print axioms one_sibling_union_under_one

def walks (a b : Nat) : Nat → Nat
  | 0 => if a == b then 1 else 0
  | n+1 => ([1,2,3].filter (· != a)).foldl (fun z c => z+walks c b n) 0

theorem at_most_three_in_eight :
    ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → walks a.val b.val 3 ≤ 3 := by decide
#print axioms at_most_three_in_eight

theorem every_two_step :
    ∀ a b : Fin 3, ∃ m : Fin 3, a ≠ m ∧ m ≠ b := by decide

theorem fixed_three_under_one : 2693120 < 3145728 := by decide
#print axioms every_two_step
#print axioms fixed_three_under_one
