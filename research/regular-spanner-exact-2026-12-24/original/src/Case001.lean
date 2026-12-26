import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase1: check 4 3 1 2 [(.direct 12,2),(.cycle 3 3,8),(.eq 2 false,6),(.eq 4 false,2),(.eq 6 false,3),(.eq 7 false,1),(.eq 8 false,2),(.eq 11 false,3),(.eq 12 false,6),(.eq 13 false,10),(.eq 0 true,16),(.eq 1 true,6),(.eq 9 true,12)]=true := by decide +kernel
#print axioms checkedCase1
