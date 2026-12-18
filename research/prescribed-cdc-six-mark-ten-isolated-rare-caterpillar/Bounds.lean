import Std

namespace FinalStar

def walkCounts : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 => let p:=walkCounts n; (2*p.2,p.1+p.2)

theorem all_walks_accounted (n : Nat) :
    (walkCounts n).1 + 2*(walkCounts n).2 = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [walkCounts, Nat.pow_succ]
    omega

example : 10240*8 = 5*16384 := by decide
example : 21*8 > 5*32 := by decide
example : 25 > 16 := by decide
example : 15120*128 = 1935360 := by decide
example : 105 * 512 = 53760 := by decide
example : 2*(18+200+63*217)+2 = 27780 := by decide
#print axioms all_walks_accounted
end FinalStar

namespace PositivePaths

theorem same_at_positive_most_half (n : Nat) :
    (FinalStar.walkCounts (n+1)).1 ≤ 2^n := by
  change 2*(FinalStar.walkCounts n).2 ≤ 2^n
  have h := FinalStar.all_walks_accounted n
  omega

example : 191 < 200 := by decide
example : 25*16 > 3*128 := by decide
example : 21*4 > 32 := by decide
end PositivePaths
