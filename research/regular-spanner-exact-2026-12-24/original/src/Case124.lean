import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase124: check 14 7 6 4 [(.direct 38,1),(.direct 74,1),(.cycle 10 5,8),(.eq 2 false,8),(.eq 4 false,1),(.eq 5 false,3),(.eq 7 false,1),(.eq 8 false,2),(.eq 9 false,3),(.eq 10 false,3),(.eq 11 false,4),(.eq 13 false,4),(.eq 14 false,5),(.eq 15 false,6),(.eq 16 false,4),(.eq 17 false,5),(.eq 18 false,5),(.eq 19 false,6),(.eq 20 false,6),(.eq 21 false,6),(.eq 24 false,4),(.eq 25 false,5),(.eq 26 false,6),(.eq 27 false,8),(.eq 28 false,9),(.eq 29 false,10),(.eq 30 false,11),(.eq 31 false,11),(.eq 32 false,12),(.eq 0 true,32),(.eq 1 true,8),(.eq 22 true,24)]=true := by decide +kernel
#print axioms checkedCase124
