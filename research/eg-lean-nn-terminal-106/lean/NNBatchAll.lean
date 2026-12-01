import NNBatch00
import NNBatch01
import NNBatch02
import NNBatch03
import NNBatch04
import NNBatch05
import NNBatch06
import NNBatch07
import NNBatch08
import NNBatch09
import NNBatch10
import NNBatch11
import NNBatch12
import NNBatch13
namespace TriangleLift.Reflection.Batch
def rows : List Case := rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10 ++ rows11 ++ rows12 ++ rows13
theorem all_checked : rows.all acceptCase = true := by
  simp only [rows, List.all_append, checked00, checked01, checked02, checked03, checked04, checked05, checked06, checked07, checked08, checked09, checked10, checked11, checked12, checked13, Bool.and_self]
theorem exact_count : rows.length=106 := by rfl
theorem all_covered : ∀ c ∈ rows, Covered c := batch_sound rows all_checked
#print axioms all_covered
end TriangleLift.Reflection.Batch
