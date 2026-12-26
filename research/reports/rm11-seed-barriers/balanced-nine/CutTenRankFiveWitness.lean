import Lean
namespace CutTenRankFiveWitness
def short : List Nat := [0, 1, 2, 4, 8, 16, 10, 30, 27, 20]
def long : List Nat := [132, 150, 137, 128, 158, 165, 183, 188, 184, 180, 218, 211, 194, 212, 217, 250, 255, 248, 239, 237, 254]
def points : List Nat := short ++ long
def odd (x : Nat) : Nat → Bool
  | 0 => false
  | n+1 => (x % 2 == 1) != odd (x/2) n
def cut (a : Nat) : Nat :=
  (points.filter fun x => odd (a &&& x) 8).length

theorem pointData : points.Nodup ∧ points.length = 31 ∧ short.length = 10 := by decide
theorem shortRankData :
    (short.all fun x => x < 32) = true ∧
    ([0,1,2,4,8,16].all fun x => short.contains x) = true := by decide
theorem attained : cut 128 = 21 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem allCuts :
    (List.range 255).all (fun a => cut (a+1) >= 10 && cut (a+1) <= 21) = true := by decide
#print axioms allCuts
#print axioms shortRankData
end CutTenRankFiveWitness
