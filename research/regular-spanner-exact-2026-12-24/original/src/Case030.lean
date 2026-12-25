import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase30: check 8 4 3 3 [(.direct 22,1),(.direct 42,1),(.direct 60,1),(.cycle 6 3,8),(.eq 2 false,4),(.eq 5 false,1),(.eq 6 false,1),(.eq 8 false,1),(.eq 9 false,2),(.eq 11 false,1),(.eq 12 false,1),(.eq 13 false,2),(.eq 15 false,1),(.eq 16 false,2),(.eq 17 false,6),(.eq 18 false,7),(.eq 19 false,7),(.eq 20 false,8),(.eq 0 true,15),(.eq 1 true,3),(.eq 14 true,15)]=true := by decide +kernel
#print axioms checkedCase30
