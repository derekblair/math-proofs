import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase43: check 8 7 1 4 [(.direct 28,2),(.direct 54,2),(.direct 78,2),(.cycle 5 2,8),(.cycle 5 5,2),(.cycle 5 7,2),(.eq 2 false,8),(.eq 4 false,2),(.eq 5 false,3),(.eq 6 false,4),(.eq 9 false,2),(.eq 10 false,4),(.eq 11 false,4),(.eq 12 false,5),(.eq 13 false,5),(.eq 14 false,5),(.eq 15 false,5),(.eq 16 false,6),(.eq 19 false,6),(.eq 20 false,10),(.eq 21 false,11),(.eq 22 false,12),(.eq 23 false,15),(.eq 24 false,17),(.eq 25 false,17),(.eq 26 false,17),(.eq 27 false,18),(.eq 0 true,34),(.eq 1 true,8),(.eq 17 true,29)]=true := by decide +kernel
#print axioms checkedCase43
