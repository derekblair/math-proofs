import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase33: check 8 5 4 2 [(.direct 22,2),(.direct 42,2),(.direct 60,1),(.cycle 6 2,6),(.cycle 6 3,6),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 6 false,1),(.eq 11 false,1),(.eq 12 false,2),(.eq 13 false,3),(.eq 16 false,6),(.eq 17 false,10),(.eq 18 false,11),(.eq 19 false,11),(.eq 20 false,12),(.eq 0 true,24),(.eq 1 true,6),(.eq 14 true,24)]=true := by decide +kernel
#print axioms checkedCase33
