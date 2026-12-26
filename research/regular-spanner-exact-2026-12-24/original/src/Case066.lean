import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase66: check 10 5 4 3 [(.direct 26,1),(.direct 50,1),(.cycle 7 3,6),(.eq 2 false,3),(.eq 4 false,1),(.eq 5 false,1),(.eq 9 false,1),(.eq 10 false,2),(.eq 12 false,1),(.eq 13 false,1),(.eq 14 false,1),(.eq 15 false,1),(.eq 17 false,1),(.eq 18 false,2),(.eq 19 false,5),(.eq 20 false,5),(.eq 21 false,5),(.eq 22 false,5),(.eq 23 false,6),(.eq 0 true,13),(.eq 1 true,2),(.eq 6 true,1),(.eq 7 true,1),(.eq 16 true,12)]=true := by decide +kernel
#print axioms checkedCase66
