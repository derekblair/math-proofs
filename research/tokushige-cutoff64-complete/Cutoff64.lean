import Lean

namespace TokushigeCutoff

/-- Three fibers of size at most 22, at an admissible width. -/
theorem cutoff64 (a b c n : Nat) (hsize : n = a + b + c)
    (ha : a ≤ 22) (hb : b ≤ 22) (hc : c ≤ 22)
    (hmod : n % 3 = 1) : n ≤ 64 := by
  omega

/-- Restoring 3t positions with t matches preserves the integer-scaled discrepancy. -/
theorem restore_balanced (n m t : Int) :
    3 * (m + t) - (n + 3 * t) = 3 * m - n := by
  omega

/-- Number of matches in one row and one shift, represented by a list of booleans. -/
def matchCount : List Bool → Nat
  | [] => 0
  | x :: xs => if x then matchCount xs + 1 else matchCount xs

theorem matches_append (xs ys : List Bool) :
    matchCount (xs ++ ys) = matchCount xs + matchCount ys := by
  induction xs with
  | nil => simp [matchCount]
  | cons x xs ih =>
      cases x <;> simp [matchCount, ih] <;> omega

/-- The list order is immaterial to the count; concatenate the balanced block. -/
theorem restore_block (kept block : List Bool) (t : Nat)
    (hsize : block.length = 3 * t) (hmatch : matchCount block = t) :
    (3 : Int) * (matchCount (kept ++ block) : Int) - ((kept ++ block).length : Int) =
      3 * (matchCount kept : Int) - (kept.length : Int) := by
  rw [matches_append, List.length_append, hmatch, hsize]
  omega

/-- A larger admissible width has a fiber to which a width-23 lemma applies. -/
theorem large_fiber (a b c n : Nat) (hsize : n = a + b + c)
    (hmod : n % 3 = 1) (hlarge : 64 < n) :
    23 ≤ a ∨ 23 ≤ b ∨ 23 ≤ c := by
  omega

/-- Apply balanced restoration simultaneously to each row and each global shift. -/
theorem restore_all_rows {Row : Type} (kept block : Row → Fin 3 → List Bool)
    (t : Nat) (limit : Row → Nat)
    (hsize : ∀ r s, (block r s).length = 3 * t)
    (hmatch : ∀ r s, matchCount (block r s) = t) :
    (∀ r s, ((3 : Int) * (matchCount (kept r s ++ block r s) : Int) -
       ((kept r s ++ block r s).length : Int)).natAbs < limit r) ↔
    (∀ r s, ((3 : Int) * (matchCount (kept r s) : Int) -
       ((kept r s).length : Int)).natAbs < limit r) := by
  constructor <;> intro h r s
  · simpa only [restore_block (kept r s) (block r s) t (hsize r s) (hmatch r s)]
      using h r s
  · rw [restore_block (kept r s) (block r s) t (hsize r s) (hmatch r s)]
    exact h r s

end TokushigeCutoff

#print axioms TokushigeCutoff.cutoff64
#print axioms TokushigeCutoff.restore_balanced
#print axioms TokushigeCutoff.restore_block
#print axioms TokushigeCutoff.large_fiber
#print axioms TokushigeCutoff.restore_all_rows
