import MathProofs.Erdos151.RamseyFullSideMasks

/-! The two lists are checked against all nondecreasing quadruples of
independent masks. Keep the lists explicit so the joint check need
not reduce the group search again. -/
namespace Erdos151.MarkSums.FullSide

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def six : List (List ℕ) :=
  [[1,2,20,24],[1,6,10,16],[2,5,9,16],[4,8,17,18],[4,9,10,16],
   [5,6,8,16]]

theorem list_six : profiles 6 = six := by decide +kernel

def seven : List (List ℕ) :=
  [[1,2,20,25],[1,2,20,26],[1,2,21,24],[1,2,22,24],[1,6,10,17],
   [1,6,10,18],[1,6,10,20],[1,6,10,24],[1,6,16,26],[1,6,18,24],
   [1,6,20,24],[1,10,16,22],[1,10,18,20],[1,10,20,24],[1,18,20,24],
   [2,5,9,17],[2,5,9,18],[2,5,9,20],[2,5,9,24],[2,5,16,25],
   [2,5,17,24],[2,5,20,24],[2,9,16,21],[2,9,17,20],[2,9,20,24],
   [2,17,20,24],[4,8,17,22],[4,8,17,26],[4,8,18,21],[4,8,18,25],
   [4,9,10,17],[4,9,10,18],[4,9,10,20],[4,9,10,24],[4,9,16,26],
   [4,9,17,18],[4,9,18,24],[4,10,16,25],[4,10,17,18],[4,10,17,24],
   [4,17,18,24],[5,6,8,17],[5,6,8,18],[5,6,8,20],[5,6,8,24],
   [5,6,9,16],[5,6,10,16],[5,6,16,24],[5,8,16,22],[5,8,17,18],
   [5,8,18,20],[5,9,10,16],[5,9,16,18],[6,8,16,21],[6,8,17,18],
   [6,8,17,20],[6,9,10,16],[6,10,16,17],[8,17,18,20],[9,10,16,20]]

theorem list_seven : profiles 7 = seven := by decide +kernel

end Erdos151.MarkSums.FullSide
