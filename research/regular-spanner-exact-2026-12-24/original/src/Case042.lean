import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase42: check 8 7 2 3 [(.direct 26,2),(.direct 50,2),(.direct 72,2),(.cycle 5 2,8),(.cycle 5 5,2),(.cycle 5 7,2),(.eq 2 false,8),(.eq 4 false,2),(.eq 5 false,3),(.eq 6 false,4),(.eq 9 false,2),(.eq 10 false,4),(.eq 11 false,4),(.eq 12 false,5),(.eq 13 false,5),(.eq 14 false,5),(.eq 15 false,5),(.eq 18 false,6),(.eq 19 false,10),(.eq 20 false,11),(.eq 21 false,12),(.eq 22 false,15),(.eq 23 false,17),(.eq 24 false,17),(.eq 25 false,17),(.eq 0 true,34),(.eq 1 true,8),(.eq 16 true,29)]=true := by decide +kernel
#print axioms checkedCase42
