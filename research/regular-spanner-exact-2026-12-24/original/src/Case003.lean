import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase3: check 5 2 1 2 [(.cycle 3 2,6),(.eq 2 false,12),(.eq 6 false,3),(.eq 7 false,6),(.eq 10 false,3),(.eq 11 false,6),(.eq 0 true,30),(.eq 1 true,12),(.eq 8 true,12)]=true := by decide +kernel
#print axioms checkedCase3
