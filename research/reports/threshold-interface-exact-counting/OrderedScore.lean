import Lean
namespace OrderedScore
theorem fredman_strict (a b c d : Int) :
    a+b < c+d ↔ a-c < d-b := by omega
theorem fredman_weak (a b c d : Int) :
    a+b ≤ c+d ↔ a-c ≤ d-b := by omega
theorem equality_by_cuts (x : Int) :
    (if x ≤ 0 then (1:Int) else 0) - (if x < 0 then 1 else 0)
      = (if x = 0 then 1 else 0) := by
  split <;> split <;> split <;> omega
#print axioms fredman_strict
#print axioms equality_by_cuts
end OrderedScore
