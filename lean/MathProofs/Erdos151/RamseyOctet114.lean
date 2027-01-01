import MathProofs.Erdos151.RamseyBlanks114

/-! Forget the mark mask in the eight selected records. Check every possible
choice of the four marks within the graph. -/
namespace Erdos151.Blanks114

def table (i : ℕ) := (Trace113.records.getD i ([],0)).1
def octet := [table 0,table 1,table 2,table 5,table 8,table 9,table 12,table 14]

set_option maxHeartbeats 80000000
set_option maxRecDepth 16384

private theorem pass0 : test 24 (table 0) = true := by decide +kernel
private theorem pass1 : test 24 (table 1) = true := by decide +kernel
private theorem pass2 : test 24 (table 2) = true := by decide +kernel
private theorem pass5 : test 24 (table 5) = true := by decide +kernel
private theorem pass8 : test 24 (table 8) = true := by decide +kernel
private theorem pass9 : test 24 (table 9) = true := by decide +kernel
private theorem pass12 : test 24 (table 12) = true := by decide +kernel
private theorem pass14 : test 24 (table 14) = true := by decide +kernel

theorem octet_test : octet.all (test 24) = true := by
  simp only [octet,List.all_cons,List.all_nil,pass0,pass1,pass2,pass5,pass8,pass9,pass12,
    pass14,Bool.and_true]

end Erdos151.Blanks114
