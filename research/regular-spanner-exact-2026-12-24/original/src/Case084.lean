import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase84: check 11 6 5 3 [(.direct 30,2),(.direct 58,1),(.direct 84,1),(.cycle 8 3,4),(.cycle 8 4,4),(.cycle 8 5,6),(.eq 2 false,8),(.eq 4 false,3),(.eq 6 false,1),(.eq 8 false,1),(.eq 9 false,2),(.eq 11 false,4),(.eq 12 false,4),(.eq 13 false,4),(.eq 14 false,3),(.eq 15 false,4),(.eq 16 false,4),(.eq 17 false,5),(.eq 20 false,4),(.eq 21 false,8),(.eq 22 false,12),(.eq 23 false,13),(.eq 24 false,14),(.eq 25 false,15),(.eq 26 false,16),(.eq 0 true,33),(.eq 1 true,8),(.eq 18 true,32)]=true := by decide +kernel
#print axioms checkedCase84
