import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase26: check 8 2 2 4 [(.direct 20,2),(.direct 38,2),(.cycle 6 3,10),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 7 false,1),(.eq 9 false,3),(.eq 11 false,2),(.eq 12 false,2),(.eq 15 false,3),(.eq 16 false,8),(.eq 17 false,9),(.eq 18 false,10),(.eq 19 false,11),(.eq 0 true,20),(.eq 1 true,6),(.eq 13 true,19)]=true := by decide +kernel
#print axioms checkedCase26
