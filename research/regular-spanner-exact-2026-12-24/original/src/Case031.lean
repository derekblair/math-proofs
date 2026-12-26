import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase31: check 8 4 2 4 [(.direct 24,1),(.direct 46,1),(.direct 66,1),(.cycle 6 3,8),(.eq 2 false,4),(.eq 5 false,1),(.eq 6 false,1),(.eq 8 false,1),(.eq 9 false,2),(.eq 11 false,1),(.eq 12 false,1),(.eq 13 false,2),(.eq 14 false,2),(.eq 16 false,1),(.eq 17 false,2),(.eq 18 false,6),(.eq 19 false,7),(.eq 20 false,7),(.eq 21 false,8),(.eq 22 false,10),(.eq 0 true,15),(.eq 1 true,3),(.eq 15 true,15)]=true := by decide +kernel
#print axioms checkedCase31
