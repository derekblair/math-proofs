import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase47: check 9 4 3 3 [(.direct 22,1),(.cycle 6 3,6),(.eq 2 false,9),(.eq 4 false,1),(.eq 6 false,1),(.eq 7 false,3),(.eq 9 false,4),(.eq 10 false,4),(.eq 11 false,5),(.eq 12 false,6),(.eq 13 false,6),(.eq 16 false,3),(.eq 17 false,5),(.eq 18 false,6),(.eq 19 false,7),(.eq 20 false,9),(.eq 0 true,30),(.eq 1 true,9),(.eq 14 true,18)]=true := by decide +kernel
#print axioms checkedCase47
