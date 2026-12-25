import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase145: check 15 8 6 5 [(.direct 44,1),(.direct 86,1),(.direct 126,1),(.cycle 11 3,6),(.cycle 11 11,3),(.eq 2 false,4),(.eq 4 false,1),(.eq 5 false,2),(.eq 6 false,2),(.eq 11 false,1),(.eq 12 false,1),(.eq 13 false,1),(.eq 14 false,2),(.eq 15 false,1),(.eq 16 false,1),(.eq 17 false,2),(.eq 18 false,2),(.eq 19 false,2),(.eq 20 false,2),(.eq 21 false,3),(.eq 22 false,3),(.eq 23 false,2),(.eq 24 false,3),(.eq 26 false,1),(.eq 27 false,2),(.eq 28 false,7),(.eq 29 false,7),(.eq 30 false,8),(.eq 31 false,8),(.eq 32 false,8),(.eq 33 false,8),(.eq 34 false,9),(.eq 35 false,9),(.eq 36 false,10),(.eq 37 false,12),(.eq 0 true,21),(.eq 1 true,3),(.eq 7 true,1),(.eq 8 true,1),(.eq 25 true,20)]=true := by decide +kernel
#print axioms checkedCase145
