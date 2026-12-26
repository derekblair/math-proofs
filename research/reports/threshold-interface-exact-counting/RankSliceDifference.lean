import Lean
namespace RankSliceDifference
def dot : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1*p.2 + dot ps
theorem neg_columns (v : List (Int × Int)) :
    dot (v.map (fun p => (p.1, -p.2))) = -dot v := by
  induction v with
  | nil => decide
  | cons p ps ih =>
    simp only [List.map_cons, dot, Int.mul_neg, ih]
    omega
theorem attained_diff (a b c d : Int) (x y : List (Int × Int)) :
    (a+b+dot x)-(c+d+dot y) =
      (a-c) + dot x + dot (y.map (fun p => (p.1,-p.2))) + (b-d) := by
  rw [neg_columns]
  omega
#print axioms attained_diff
end RankSliceDifference
