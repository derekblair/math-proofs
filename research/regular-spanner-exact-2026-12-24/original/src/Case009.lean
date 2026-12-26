import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase9: check 6 3 1 3 [(.direct 16,1),(.direct 30,1),(.cycle 4 3,6),(.eq 2 false,3),(.eq 5 false,1),(.eq 6 false,1),(.eq 7 false,2),(.eq 9 false,1),(.eq 10 false,1),(.eq 12 false,1),(.eq 13 false,2),(.eq 14 false,4),(.eq 15 false,5),(.eq 16 false,7),(.eq 0 true,10),(.eq 1 true,2),(.eq 11 true,10)]=true := by decide +kernel
#print axioms checkedCase9
