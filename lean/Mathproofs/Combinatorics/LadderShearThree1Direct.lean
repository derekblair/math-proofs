import Mathproofs.Combinatorics.LadderShearThreeReplay

namespace Mathproofs.LadderShearThree1Direct
open Mathproofs.LadderShearThreeReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def row0 : Direct := ((1,0,0,0,3,0),[4, 0, 4, 0, 0, 1, 3, 1, 4, 3, 3, 1],[4, 1, 3, 1, 0, 4])
theorem good0 : validDirect row0 = true := by decide

def row1 : Direct := ((1,0,0,0,9,0),[0, 4, 0, 1, 1, 3, 1, 4, 4, 3],[0, 3, 4, 4, 3, 1, 1, 0])
theorem good1 : validDirect row1 = true := by decide

def row2 : Direct := ((1,0,0,0,9,1),[4, 0, 4, 1, 0, 4, 4, 1, 3, 1, 3, 1],[1, 4, 1, 1, 4, 3, 3, 4, 0, 0])
theorem good2 : validDirect row2 = true := by decide

def row3 : Direct := ((1,0,0,0,9,2),[4, 0, 4, 0, 0, 1, 3, 1, 4, 3, 3, 1],[4, 1, 3, 1, 0, 4])
theorem good3 : validDirect row3 = true := by decide

def row4 : Direct := ((1,0,0,0,27,0),[0, 4, 0, 1, 1, 3, 1, 4, 4, 3],[0, 3, 4, 4, 3, 1, 1, 0])
theorem good4 : validDirect row4 = true := by decide

def row5 : Direct := ((1,0,0,1,3,0),[1, 3, 4, 3, 4, 4, 1, 0, 4, 1, 1, 0],[1, 3, 3, 3, 4, 0, 0, 0, 1, 4])
theorem good5 : validDirect row5 = true := by decide

def row6 : Direct := ((1,0,0,1,9,0),[3, 3, 4, 3, 4, 4, 1, 0, 1, 1, 0, 0],[3, 1, 1, 3, 4, 3, 4, 0, 0, 1, 0, 3, 1, 4, 4, 0])
theorem good6 : validDirect row6 = true := by decide

def row7 : Direct := ((1,0,0,1,9,1),[1, 3, 4, 3, 4, 4, 1, 0, 4, 1, 1, 0],[1, 3, 3, 3, 4, 0, 0, 0, 1, 4])
theorem good7 : validDirect row7 = true := by decide

def row8 : Direct := ((1,0,0,1,9,2),[4, 3, 1, 0, 3, 1, 4, 0],[1, 1, 3, 3, 0, 4, 4, 0, 0, 4, 1, 1, 3, 4])
theorem good8 : validDirect row8 = true := by decide

def row9 : Direct := ((1,0,0,1,27,0),[3, 3, 4, 3, 4, 4, 1, 0, 1, 1, 0, 0],[3, 1, 1, 3, 4, 3, 4, 0, 0, 1, 0, 3, 1, 4, 4, 0])
theorem good9 : validDirect row9 = true := by decide

def row10 : Direct := ((1,0,0,2,3,0),[0, 1, 0, 0, 3, 4, 3, 3],[0, 0, 0, 4, 0, 4, 3, 3, 1, 0, 1, 3, 3, 3])
theorem good10 : validDirect row10 = true := by decide

def row11 : Direct := ((1,0,0,2,9,0),[0, 1, 1, 0, 3, 1, 3, 4, 4, 4, 0, 3],[3, 3, 1, 0, 4, 3, 1, 4, 0, 0])
theorem good11 : validDirect row11 = true := by decide

def row12 : Direct := ((1,0,0,2,9,1),[0, 1, 1, 0, 3, 1, 3, 4, 4, 4, 0, 3],[3, 3, 1, 0, 4, 3, 1, 4, 0, 0])
theorem good12 : validDirect row12 = true := by decide

def row13 : Direct := ((1,0,0,2,9,2),[4, 0, 3, 0, 1, 3, 4, 1],[3, 1, 0, 3, 3, 4, 3, 1, 0, 0, 4, 0])
theorem good13 : validDirect row13 = true := by decide

def row14 : Direct := ((1,0,0,2,27,0),[0, 1, 1, 0, 3, 1, 3, 4, 4, 4, 0, 3],[3, 3, 1, 0, 4, 3, 1, 4, 0, 0])
theorem good14 : validDirect row14 = true := by decide

def row15 : Direct := ((1,0,1,0,3,0),[4, 3, 1, 4, 0, 1, 3, 1, 0, 4, 3, 4, 0, 1],[0, 0, 1, 3, 3, 3, 4, 0])
theorem good15 : validDirect row15 = true := by decide

def row16 : Direct := ((1,0,1,0,9,0),[0, 1, 0, 0, 3, 4, 3, 3],[0, 0, 0, 4, 0, 4, 3, 3, 1, 0, 1, 3, 3, 3])
theorem good16 : validDirect row16 = true := by decide

def row17 : Direct := ((1,0,1,0,9,1),[0, 1, 0, 0, 3, 4, 3, 3],[0, 0, 0, 4, 0, 4, 3, 3, 1, 0, 1, 3, 3, 3])
theorem good17 : validDirect row17 = true := by decide

def row18 : Direct := ((1,0,1,0,9,2),[4, 0, 4, 0, 0, 1, 3, 1, 4, 3, 3, 1],[4, 1, 3, 1, 0, 4])
theorem good18 : validDirect row18 = true := by decide

def row19 : Direct := ((1,0,1,0,27,0),[0, 1, 0, 0, 3, 4, 3, 3],[0, 0, 0, 4, 0, 4, 3, 3, 1, 0, 1, 3, 3, 3])
theorem good19 : validDirect row19 = true := by decide

def row20 : Direct := ((1,0,1,1,3,0),[4, 1, 3, 1, 3, 4, 0, 4, 0, 1],[1, 4, 3, 1, 1, 0, 0, 4, 3, 4])
theorem good20 : validDirect row20 = true := by decide

def row21 : Direct := ((1,0,1,1,9,0),[4, 1, 3, 1, 3, 4, 0, 4, 0, 1],[1, 4, 3, 1, 1, 0, 0, 4, 3, 4])
theorem good21 : validDirect row21 = true := by decide

def row22 : Direct := ((1,0,1,1,9,1),[1, 1, 0, 1, 0, 4, 3, 4, 1, 3, 4, 4],[4, 3, 1, 0, 3, 4, 0, 0, 1, 3])
theorem good22 : validDirect row22 = true := by decide

def row23 : Direct := ((1,0,1,1,9,2),[0, 4, 3, 4, 4, 1, 0, 1, 1, 3],[0, 0, 1, 1, 3, 4, 0, 4, 3, 3])
theorem good23 : validDirect row23 = true := by decide

def row24 : Direct := ((1,0,1,1,27,0),[4, 1, 3, 1, 3, 4, 0, 4, 0, 1],[1, 4, 3, 1, 1, 0, 0, 4, 3, 4])
theorem good24 : validDirect row24 = true := by decide

def row25 : Direct := ((1,0,1,2,3,0),[1, 3, 4, 3, 4, 4, 1, 0, 4, 1, 1, 0],[1, 3, 3, 3, 4, 0, 0, 0, 1, 4])
theorem good25 : validDirect row25 = true := by decide

def row26 : Direct := ((1,0,1,2,9,0),[4, 1, 3, 1, 3, 4, 0, 4, 0, 1],[1, 4, 3, 1, 1, 0, 0, 4, 3, 4])
theorem good26 : validDirect row26 = true := by decide

def row27 : Direct := ((1,0,1,2,9,1),[0, 1, 3, 3, 0, 0, 0, 4, 3, 3],[1, 0, 1, 1, 3, 4, 4, 3, 0, 4])
theorem good27 : validDirect row27 = true := by decide

def row28 : Direct := ((1,0,1,2,9,2),[3, 4, 4, 3, 1, 1, 0, 0],[3, 1, 3, 4, 3, 3, 3, 0, 0, 1, 0, 0, 4, 0])
theorem good28 : validDirect row28 = true := by decide

def row29 : Direct := ((1,0,1,2,27,0),[4, 1, 3, 1, 3, 4, 0, 4, 0, 1],[1, 4, 3, 1, 1, 0, 0, 4, 3, 4])
theorem good29 : validDirect row29 = true := by decide

def row30 : Direct := ((1,1,0,0,3,0),[4, 3, 4, 1, 1, 3, 1, 4, 4, 4, 0, 1, 0, 1],[4, 3, 4, 3, 1, 0, 4, 0, 4, 0, 1, 3, 1, 3, 0, 1])
theorem good30 : validDirect row30 = true := by decide

def row31 : Direct := ((1,1,0,0,9,0),[4, 3, 0, 1, 3, 4, 3, 1, 0, 4, 0, 1],[1, 0, 1, 0, 3, 3, 4, 4])
theorem good31 : validDirect row31 = true := by decide

def row32 : Direct := ((1,1,0,0,9,1),[0, 1, 0, 3, 3, 4],[0, 1, 1, 0, 4, 3, 1, 0, 1, 3, 4, 4, 4, 3])
theorem good32 : validDirect row32 = true := by decide

def row33 : Direct := ((1,1,0,0,9,2),[3, 4, 4, 3, 1, 0, 1, 0],[1, 3, 4, 4, 0, 1])
theorem good33 : validDirect row33 = true := by decide

def row34 : Direct := ((1,1,0,0,27,0),[4, 3, 0, 1, 3, 4, 3, 1, 0, 4, 0, 1],[1, 0, 1, 0, 3, 3, 4, 4])
theorem good34 : validDirect row34 = true := by decide

def slots : List Slot := [row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1]
#print axioms good34

end Mathproofs.LadderShearThree1Direct
