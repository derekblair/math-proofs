import Mathproofs.Combinatorics.LadderShearThreeReplay

namespace Mathproofs.LadderShearThree4Direct
open Mathproofs.LadderShearThreeReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def row0 : Direct := ((4,0,0,0,9,0),[1, 0, 4, 3, 3, 3, 4, 4, 3, 0, 0, 0, 0, 1, 1, 1, 3, 4],[3, 0, 3, 4, 3, 1, 0, 0])
theorem good0 : validDirect row0 = true := by decide

def row1 : Direct := ((4,0,0,0,27,0),[1, 0, 4, 3, 3, 3, 4, 4, 3, 0, 0, 0, 0, 1, 1, 1, 3, 4],[3, 0, 3, 4, 3, 1, 0, 0])
theorem good1 : validDirect row1 = true := by decide

def row2 : Direct := ((4,1,0,0,9,0),[0, 4, 0, 1, 3, 1, 4, 3, 3, 0],[1, 3, 4, 1, 1, 0, 4, 4])
theorem good2 : validDirect row2 = true := by decide

def row3 : Direct := ((4,1,0,0,9,1),[0, 4, 0, 1, 3, 1, 4, 3, 3, 0],[1, 3, 4, 1, 1, 0, 4, 4])
theorem good3 : validDirect row3 = true := by decide

def row4 : Direct := ((4,1,0,0,9,2),[0, 4, 0, 1, 3, 1, 4, 3, 3, 0],[1, 3, 4, 1, 1, 0, 4, 4])
theorem good4 : validDirect row4 = true := by decide

def row5 : Direct := ((4,1,0,0,27,0),[0, 4, 0, 1, 3, 1, 4, 3, 3, 0],[1, 3, 4, 1, 1, 0, 4, 4])
theorem good5 : validDirect row5 = true := by decide

def slots : List Slot := [row0.1, row1.1, row2.1, row3.1, row4.1, row5.1]
#print axioms good5

end Mathproofs.LadderShearThree4Direct
