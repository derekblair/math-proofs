import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase21: check 7 4 1 4 [(.direct 22,2),(.direct 42,1),(.direct 60,1),(.cycle 5 3,8),(.cycle 5 4,2),(.eq 2 false,4),(.eq 4 false,2),(.eq 6 false,1),(.eq 7 false,1),(.eq 8 false,2),(.eq 11 false,1),(.eq 12 false,1),(.eq 13 false,2),(.eq 15 false,1),(.eq 16 false,2),(.eq 17 false,8),(.eq 18 false,8),(.eq 19 false,9),(.eq 20 false,11),(.eq 21 false,12),(.eq 0 true,15),(.eq 1 true,3),(.eq 14 true,18)]=true := by decide +kernel
#print axioms checkedCase21
