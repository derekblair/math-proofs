set_option maxHeartbeats 0
namespace TokushigeFiveResidual
theorem row2_0 : rowPacked 2 (0,0,7) = 210 := by decide
theorem row2_1 : rowPacked 2 (0,1,6) = 210 := by decide
theorem row2_2 : rowPacked 2 (0,2,5) = 21474836690 := by decide
theorem row2_3 : rowPacked 2 (0,3,4) = 51539607762 := by decide
theorem row2_4 : rowPacked 2 (0,4,3) = 51539607762 := by decide
theorem row2_5 : rowPacked 2 (0,5,2) = 21474836690 := by decide
theorem row2_6 : rowPacked 2 (0,6,1) = 210 := by decide
theorem row2_7 : rowPacked 2 (0,7,0) = 210 := by decide
theorem row2_8 : rowPacked 2 (1,0,6) = 210 := by decide
theorem row2_9 : rowPacked 2 (1,1,5) = 42949673170 := by decide
theorem row2_10 : rowPacked 2 (1,2,4) = 4611686069966995666 := by decide
theorem row2_11 : rowPacked 2 (1,3,3) = 6917529082401915090 := by decide
theorem row2_12 : rowPacked 2 (1,4,2) = 4611686069966995666 := by decide
theorem row2_13 : rowPacked 2 (1,5,1) = 42949673170 := by decide
theorem row2_14 : rowPacked 2 (1,6,0) = 210 := by decide
theorem row2_15 : rowPacked 2 (2,0,5) = 21474836690 := by decide
theorem row2_16 : rowPacked 2 (2,1,4) = 4611686069966995666 := by decide
theorem row2_17 : rowPacked 2 (2,2,3) = 1237940047355830870497820882 := by decide
theorem row2_18 : rowPacked 2 (2,3,2) = 1237940047355830870497820882 := by decide
theorem row2_19 : rowPacked 2 (2,4,1) = 4611686069966995666 := by decide
theorem row2_20 : rowPacked 2 (2,5,0) = 21474836690 := by decide
theorem row2_21 : rowPacked 2 (3,0,4) = 51539607762 := by decide
theorem row2_22 : rowPacked 2 (3,1,3) = 6917529082401915090 := by decide
theorem row2_23 : rowPacked 2 (3,2,2) = 1237940047355830870497820882 := by decide
theorem row2_24 : rowPacked 2 (3,3,1) = 6917529082401915090 := by decide
theorem row2_25 : rowPacked 2 (3,4,0) = 51539607762 := by decide
theorem row2_26 : rowPacked 2 (4,0,3) = 51539607762 := by decide
theorem row2_27 : rowPacked 2 (4,1,2) = 4611686069966995666 := by decide
theorem row2_28 : rowPacked 2 (4,2,1) = 4611686069966995666 := by decide
theorem row2_29 : rowPacked 2 (4,3,0) = 51539607762 := by decide
theorem row2_30 : rowPacked 2 (5,0,2) = 21474836690 := by decide
theorem row2_31 : rowPacked 2 (5,1,1) = 42949673170 := by decide
theorem row2_32 : rowPacked 2 (5,2,0) = 21474836690 := by decide
theorem row2_33 : rowPacked 2 (6,0,1) = 210 := by decide
theorem row2_34 : rowPacked 2 (6,1,0) = 210 := by decide
theorem row2_35 : rowPacked 2 (7,0,0) = 210 := by decide
theorem mapped2 : (comps 7).map (rowPacked 2) = [210, 210, 21474836690, 51539607762, 51539607762, 21474836690, 210, 210, 210, 42949673170, 4611686069966995666, 6917529082401915090, 4611686069966995666, 42949673170, 210, 21474836690, 4611686069966995666, 1237940047355830870497820882, 1237940047355830870497820882, 4611686069966995666, 21474836690, 51539607762, 6917529082401915090, 1237940047355830870497820882, 6917529082401915090, 51539607762, 51539607762, 4611686069966995666, 4611686069966995666, 51539607762, 21474836690, 42949673170, 21474836690, 210, 210, 210] := by
  change [rowPacked 2 (0,0,7), rowPacked 2 (0,1,6), rowPacked 2 (0,2,5), rowPacked 2 (0,3,4), rowPacked 2 (0,4,3), rowPacked 2 (0,5,2), rowPacked 2 (0,6,1), rowPacked 2 (0,7,0), rowPacked 2 (1,0,6), rowPacked 2 (1,1,5), rowPacked 2 (1,2,4), rowPacked 2 (1,3,3), rowPacked 2 (1,4,2), rowPacked 2 (1,5,1), rowPacked 2 (1,6,0), rowPacked 2 (2,0,5), rowPacked 2 (2,1,4), rowPacked 2 (2,2,3), rowPacked 2 (2,3,2), rowPacked 2 (2,4,1), rowPacked 2 (2,5,0), rowPacked 2 (3,0,4), rowPacked 2 (3,1,3), rowPacked 2 (3,2,2), rowPacked 2 (3,3,1), rowPacked 2 (3,4,0), rowPacked 2 (4,0,3), rowPacked 2 (4,1,2), rowPacked 2 (4,2,1), rowPacked 2 (4,3,0), rowPacked 2 (5,0,2), rowPacked 2 (5,1,1), rowPacked 2 (5,2,0), rowPacked 2 (6,0,1), rowPacked 2 (6,1,0), rowPacked 2 (7,0,0)] = _
  rw [row2_0,row2_1,row2_2,row2_3,row2_4,row2_5,row2_6,row2_7,row2_8,row2_9,row2_10,row2_11,row2_12,row2_13,row2_14,row2_15,row2_16,row2_17,row2_18,row2_19,row2_20,row2_21,row2_22,row2_23,row2_24,row2_25,row2_26,row2_27,row2_28,row2_29,row2_30,row2_31,row2_32,row2_33,row2_34,row2_35]
theorem checked2 : checked 2 = true := by
  unfold checked
  rw [show 3 * 2 + 1 = 7 by decide,mapped2]
  decide
#print axioms checked2
end TokushigeFiveResidual
