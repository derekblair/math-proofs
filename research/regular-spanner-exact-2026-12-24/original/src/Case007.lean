import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase7: check 6 2 1 3 [(.direct 14,2),(.cycle 4 3,2),(.cycle 4 4,6),(.eq 2 false,7),(.eq 4 false,2),(.eq 7 false,3),(.eq 8 false,4),(.eq 9 false,3),(.eq 12 false,3),(.eq 13 false,6),(.eq 14 false,8),(.eq 0 true,20),(.eq 1 true,7),(.eq 10 true,14)]=true := by decide +kernel
#print axioms checkedCase7
