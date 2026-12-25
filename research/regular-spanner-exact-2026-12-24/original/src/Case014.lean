import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase14: check 6 5 1 3 [(.direct 20,2),(.direct 38,2),(.cycle 4 3,6),(.cycle 4 4,4),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 7 false,3),(.eq 8 false,2),(.eq 9 false,2),(.eq 10 false,2),(.eq 11 false,3),(.eq 12 false,3),(.eq 15 false,3),(.eq 16 false,8),(.eq 17 false,9),(.eq 18 false,12),(.eq 19 false,13),(.eq 20 false,13),(.eq 0 true,22),(.eq 1 true,6),(.eq 13 true,21)]=true := by decide +kernel
#print axioms checkedCase14
