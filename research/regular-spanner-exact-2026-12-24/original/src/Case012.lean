import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase12: check 6 5 3 1 [(.direct 16,2),(.direct 30,2),(.cycle 4 3,6),(.cycle 4 4,4),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 7 false,3),(.eq 8 false,2),(.eq 9 false,2),(.eq 10 false,2),(.eq 13 false,3),(.eq 14 false,8),(.eq 15 false,9),(.eq 16 false,12),(.eq 0 true,22),(.eq 1 true,6),(.eq 11 true,24)]=true := by decide +kernel
#print axioms checkedCase12
