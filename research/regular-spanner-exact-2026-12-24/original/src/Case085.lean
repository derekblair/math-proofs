import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase85: check 11 6 4 4 [(.direct 32,2),(.direct 62,1),(.direct 90,1),(.cycle 8 3,4),(.cycle 8 4,4),(.cycle 8 5,6),(.eq 2 false,8),(.eq 4 false,3),(.eq 6 false,1),(.eq 8 false,1),(.eq 9 false,2),(.eq 11 false,4),(.eq 12 false,4),(.eq 13 false,4),(.eq 14 false,3),(.eq 15 false,4),(.eq 16 false,4),(.eq 17 false,5),(.eq 18 false,5),(.eq 21 false,4),(.eq 22 false,8),(.eq 23 false,12),(.eq 24 false,13),(.eq 25 false,14),(.eq 26 false,15),(.eq 27 false,16),(.eq 28 false,19),(.eq 0 true,33),(.eq 1 true,8),(.eq 19 true,32)]=true := by decide +kernel
#print axioms checkedCase85
