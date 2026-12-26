set_option maxHeartbeats 0
namespace TokushigeFiveResidual
theorem row0_0 : rowPacked 0 (0,0,1) = 1 := by decide
theorem row0_1 : rowPacked 0 (0,1,0) = 1 := by decide
theorem row0_2 : rowPacked 0 (1,0,0) = 1 := by decide
theorem mapped0 : (comps 1).map (rowPacked 0) = [1, 1, 1] := by
  change [rowPacked 0 (0,0,1), rowPacked 0 (0,1,0), rowPacked 0 (1,0,0)] = _
  rw [row0_0,row0_1,row0_2]
theorem checked0 : checked 0 = true := by
  unfold checked
  rw [show 3 * 0 + 1 = 1 by decide,mapped0]
  decide
#print axioms checked0
end TokushigeFiveResidual
