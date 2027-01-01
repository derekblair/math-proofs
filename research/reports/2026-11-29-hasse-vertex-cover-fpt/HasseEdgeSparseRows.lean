import HasseEdgeVisitData
import HasseEdgeTailData

/-! The seven smallest groups and group 15, which has 51 jobs. Each check covers
four consecutive column masks and all 64 row masks. Keep these checks
independent of the positive bit counts, so either can be audited first. -/
namespace HasseCounting.Stack.Minor.Sparse
set_option maxRecDepth 8000
set_option maxHeartbeats 32000000

def first (g : Fin 8) : ℕ := [124, 188, 220, 236, 244, 248, 252, 60].getD g.val 0

/-- Check the ten visit columns, the six tail columns and the actual
codes for each batch. No determinant here is affine. -/
theorem checked (g : Fin 8) (i : Fin 4) :
    Residue.checkBatch (first g + i.val) = true ∧
    Tails.checkRow (first g + i.val) = true ∧
    (Residue.batchCodes (first g + i.val)).all (fun x => !Affine.selected x) = true := by
  fin_cases g <;> fin_cases i <;> decide +kernel

end HasseCounting.Stack.Minor.Sparse
