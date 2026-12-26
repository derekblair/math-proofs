import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase35: check 8 5 2 4 [(.direct 26,2),(.direct 50,2),(.direct 72,1),(.cycle 6 2,6),(.cycle 6 3,6),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 6 false,1),(.eq 11 false,1),(.eq 12 false,2),(.eq 13 false,3),(.eq 14 false,3),(.eq 15 false,3),(.eq 18 false,6),(.eq 19 false,10),(.eq 20 false,11),(.eq 21 false,11),(.eq 22 false,12),(.eq 23 false,15),(.eq 24 false,15),(.eq 0 true,24),(.eq 1 true,6),(.eq 16 true,24)]=true := by decide +kernel
#print axioms checkedCase35
