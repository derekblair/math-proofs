set_option maxHeartbeats 0
namespace TokushigeFiveResidual
theorem row1_0 : rowPacked 1 (0,0,4) = 12 := by decide
theorem row1_1 : rowPacked 1 (0,1,3) = 12 := by decide
theorem row1_2 : rowPacked 1 (0,2,2) = 12 := by decide
theorem row1_3 : rowPacked 1 (0,3,1) = 12 := by decide
theorem row1_4 : rowPacked 1 (0,4,0) = 12 := by decide
theorem row1_5 : rowPacked 1 (1,0,3) = 12 := by decide
theorem row1_6 : rowPacked 1 (1,1,2) = 1073741836 := by decide
theorem row1_7 : rowPacked 1 (1,2,1) = 1073741836 := by decide
theorem row1_8 : rowPacked 1 (1,3,0) = 12 := by decide
theorem row1_9 : rowPacked 1 (2,0,2) = 12 := by decide
theorem row1_10 : rowPacked 1 (2,1,1) = 1073741836 := by decide
theorem row1_11 : rowPacked 1 (2,2,0) = 12 := by decide
theorem row1_12 : rowPacked 1 (3,0,1) = 12 := by decide
theorem row1_13 : rowPacked 1 (3,1,0) = 12 := by decide
theorem row1_14 : rowPacked 1 (4,0,0) = 12 := by decide
theorem mapped1 : (comps 4).map (rowPacked 1) = [12, 12, 12, 12, 12, 12, 1073741836, 1073741836, 12, 12, 1073741836, 12, 12, 12, 12] := by
  change [rowPacked 1 (0,0,4), rowPacked 1 (0,1,3), rowPacked 1 (0,2,2), rowPacked 1 (0,3,1), rowPacked 1 (0,4,0), rowPacked 1 (1,0,3), rowPacked 1 (1,1,2), rowPacked 1 (1,2,1), rowPacked 1 (1,3,0), rowPacked 1 (2,0,2), rowPacked 1 (2,1,1), rowPacked 1 (2,2,0), rowPacked 1 (3,0,1), rowPacked 1 (3,1,0), rowPacked 1 (4,0,0)] = _
  rw [row1_0,row1_1,row1_2,row1_3,row1_4,row1_5,row1_6,row1_7,row1_8,row1_9,row1_10,row1_11,row1_12,row1_13,row1_14]
theorem checked1 : checked 1 = true := by
  unfold checked
  rw [show 3 * 1 + 1 = 4 by decide,mapped1]
  decide
#print axioms checked1
end TokushigeFiveResidual
