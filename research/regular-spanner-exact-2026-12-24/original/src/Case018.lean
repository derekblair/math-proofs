import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase18: check 7 2 1 4 [(.direct 18,1),(.cycle 5 2,6),(.eq 2 false,6),(.eq 4 false,1),(.eq 6 false,1),(.eq 9 false,2),(.eq 10 false,3),(.eq 11 false,3),(.eq 14 false,3),(.eq 15 false,5),(.eq 16 false,6),(.eq 17 false,7),(.eq 0 true,17),(.eq 1 true,6),(.eq 12 true,12)]=true := by decide +kernel
#print axioms checkedCase18
