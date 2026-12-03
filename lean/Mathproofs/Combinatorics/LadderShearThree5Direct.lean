import Mathproofs.Combinatorics.LadderShearThreeReplay

namespace Mathproofs.LadderShearThree5Direct
open Mathproofs.LadderShearThreeReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def row0 : Direct := ((5,0,0,0,9,0),[4, 1, 0, 4, 0, 1, 3, 4, 3, 1],[1, 0, 1, 1, 4, 4, 4, 3])
theorem good0 : validDirect row0 = true := by decide

def row1 : Direct := ((5,0,0,0,27,0),[4, 1, 0, 4, 0, 1, 3, 4, 3, 1],[1, 0, 1, 1, 4, 4, 4, 3])
theorem good1 : validDirect row1 = true := by decide

def row2 : Direct := ((5,0,0,1,3,0),[3, 3, 1, 0, 4, 4, 0, 1, 3, 0],[0, 4, 0, 3, 3, 1])
theorem good2 : validDirect row2 = true := by decide

def row3 : Direct := ((5,0,0,1,9,0),[3, 0, 4, 1, 1, 1, 1, 3, 4, 4, 4, 0],[4, 4, 3, 1, 1, 0, 1, 4, 0, 1, 4, 3, 4, 1])
theorem good3 : validDirect row3 = true := by decide

def row4 : Direct := ((5,0,0,1,9,1),[3, 0, 4, 1, 1, 1, 1, 3, 4, 4, 4, 0],[4, 4, 3, 1, 1, 0, 1, 4, 0, 1, 4, 3, 4, 1])
theorem good4 : validDirect row4 = true := by decide

def row5 : Direct := ((5,0,0,1,9,2),[3, 0, 4, 1, 1, 1, 1, 3, 4, 4, 4, 0],[4, 4, 3, 1, 1, 0, 1, 4, 0, 1, 4, 3, 4, 1])
theorem good5 : validDirect row5 = true := by decide

def row6 : Direct := ((5,0,0,1,27,0),[3, 1, 1, 0, 4, 3, 4, 0],[4, 4, 0, 3, 1, 1, 3, 4, 4, 0, 1, 1])
theorem good6 : validDirect row6 = true := by decide

def row7 : Direct := ((5,0,0,2,3,0),[1, 3, 4, 0, 4, 3, 1, 0],[1, 3, 1, 1, 4, 1, 4, 0, 4, 4])
theorem good7 : validDirect row7 = true := by decide

def row8 : Direct := ((5,0,0,2,9,0),[4, 1, 0, 4, 0, 1, 3, 4, 3, 1],[1, 0, 1, 1, 4, 4, 4, 3])
theorem good8 : validDirect row8 = true := by decide

def row9 : Direct := ((5,0,0,2,9,1),[4, 1, 0, 4, 0, 1, 3, 4, 3, 1],[1, 0, 1, 1, 4, 4, 4, 3])
theorem good9 : validDirect row9 = true := by decide

def row10 : Direct := ((5,0,0,2,9,2),[4, 1, 0, 4, 0, 1, 3, 4, 3, 1],[1, 0, 1, 1, 4, 4, 4, 3])
theorem good10 : validDirect row10 = true := by decide

def row11 : Direct := ((5,0,0,2,27,0),[4, 1, 0, 4, 0, 1, 3, 4, 3, 1],[1, 0, 1, 1, 4, 4, 4, 3])
theorem good11 : validDirect row11 = true := by decide

def slots : List Slot := [row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1]
#print axioms good11

end Mathproofs.LadderShearThree5Direct
