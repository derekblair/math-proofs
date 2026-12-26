import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase11: check 6 4 1 3 [(.direct 18,2),(.cycle 4 5,6),(.eq 2 false,9),(.eq 4 false,3),(.eq 7 false,4),(.eq 8 false,6),(.eq 9 false,6),(.eq 10 false,6),(.eq 11 false,6),(.eq 14 false,3),(.eq 15 false,5),(.eq 16 false,6),(.eq 17 false,12),(.eq 18 false,12),(.eq 0 true,30),(.eq 1 true,9),(.eq 12 true,17)]=true := by decide +kernel
#print axioms checkedCase11
