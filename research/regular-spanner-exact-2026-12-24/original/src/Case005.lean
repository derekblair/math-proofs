import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase5: check 5 4 1 2 [(.direct 14,2),(.cycle 3 2,6),(.eq 2 false,9),(.eq 4 false,3),(.eq 6 false,1),(.eq 7 false,4),(.eq 8 false,5),(.eq 9 false,6),(.eq 12 false,3),(.eq 13 false,5),(.eq 14 false,11),(.eq 15 false,12),(.eq 0 true,28),(.eq 1 true,9),(.eq 10 true,17)]=true := by decide +kernel
#print axioms checkedCase5
