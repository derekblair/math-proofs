import MathProofs.HasseJump.ExpressionMinimum

/-! # Counting the tests made by expression search

Count one test per candidate and key, and one final test per retained
term at the root. This is a combinatorial tally, excluding the cost of
performing a test, comparing lengths and constructing the lists.
-/

namespace HasseJump.Clique.Search
open HasseTreedepth Param

variable {n : ℕ}

def testLimit (n k : ℕ) :=
  let m := capacity n k
  horizon n * (m * trials n k m) + m

theorem testLimit_mono {i k : ℕ} (h : i ≤ k) : testLimit n i ≤ testLimit n k := by
  have sq := Nat.mul_le_mul h h
  have m : capacity n i ≤ capacity n k :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)
      (Nat.pow_le_pow_right (by decide : 0 < 2) sq)
  have u := Nat.mul_le_mul sq m
  have t : trials n i (capacity n i) ≤ trials n k (capacity n k) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h (Nat.mul_le_mul_left n h)) u) u) (Nat.mul_le_mul m m)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul m t)) m

variable (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G]

def roundTests (k j : ℕ) :=
  let xs := List.finRange n
  let ks := List.finRange k
  (keys xs ks).length * (pool xs ks (bank d G xs ks j)).length

def tests (k : ℕ) :=
  ((List.range (horizon n)).map (roundTests d G k)).sum +
    (bank d G (List.finRange n) (List.finRange k) (horizon n)).length

theorem tests_bound (k : ℕ) : tests d G k ≤ testLimit n k := by
  let m := capacity n k
  have each (j : ℕ) : roundTests d G k j ≤ m * trials n k m := by
    simp only [roundTests,keys_length,List.length_finRange]
    exact Nat.mul_le_mul_left m (by
      simpa only [List.length_finRange] using
        pool_bound d G (List.finRange n) (List.finRange k) j)
  have total := sum_map_le_of_mem (l := List.range (horizon n)) (v := roundTests d G k)
    (fun j _ => each j)
  rw [List.length_range] at total
  exact Nat.add_le_add total (by
    simpa only [List.length_finRange] using
      bank_length d G (List.finRange n) (List.finRange k) (horizon n))

/-- Mirror the stopping rule of `first`, including its untested endpoint. -/
def scanTests : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, fuel+1 => tests d G lo +
      if (search d G lo).isSome then 0 else scanTests (lo+1) fuel

theorem scan_bound (lo fuel : ℕ) :
    lo ≤ first d G lo fuel ∧ scanTests d G lo fuel ≤
      (first d G lo fuel + 1 - lo) * testLimit n (first d G lo fuel) := by
  induction fuel generalizing lo with
  | zero => simp [first,scanTests]
  | succ fuel ih =>
    rw [first,scanTests]
    cases (search d G lo).isSome with
    | true =>
      change lo ≤ lo ∧ tests d G lo ≤ (lo+1-lo)*testLimit n lo
      rw [show lo+1-lo = 1 by omega,one_mul]
      exact ⟨le_rfl,tests_bound d G lo⟩
    | false =>
      obtain ⟨le,h⟩ := ih (lo+1)
      let k := first d G (lo+1) fuel
      have above : lo+1 ≤ k := le
      have e : k+1-lo = 1 + (k+1-(lo+1)) := by omega
      change lo ≤ k ∧ tests d G lo + scanTests d G (lo+1) fuel ≤ (k+1-lo)*testLimit n k
      refine ⟨by omega,?_⟩
      rw [e,add_mul,one_mul]
      exact Nat.add_le_add ((tests_bound d G lo).trans (testLimit_mono (by omega))) h

theorem minimum_tests :
    scanTests d G 0 (n+1) + tests d G (least d G) ≤
      (least d G+2) * testLimit n (least d G) := by
  have scan := (scan_bound d G 0 (n+1)).2
  rw [Nat.sub_zero] at scan
  rw [show least d G+2 = (least d G+1)+1 by omega,add_mul,one_mul]
  exact Nat.add_le_add scan (tests_bound d G _)

end HasseJump.Clique.Search
