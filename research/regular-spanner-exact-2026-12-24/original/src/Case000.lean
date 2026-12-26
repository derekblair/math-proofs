import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase0: check 4 2 1 2 [(.direct 10,2),(.cycle 3 2,6),(.cycle 3 3,2),(.eq 2 false,6),(.eq 4 false,2),(.eq 7 false,1),(.eq 10 false,4),(.eq 11 false,6),(.eq 0 true,14),(.eq 1 true,6),(.eq 8 true,10)]=true := by decide +kernel
#print axioms checkedCase0
