import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase97: check 12 6 5 4 [(.direct 34,2),(.direct 66,2),(.direct 96,2),(.direct 124,1),(.direct 150,1),(.direct 174,1),(.cycle 9 3,10),(.cycle 9 4,5),(.cycle 9 7,3),(.eq 2 false,5),(.eq 4 false,1),(.eq 5 false,2),(.eq 6 false,2),(.eq 8 false,1),(.eq 9 false,1),(.eq 11 false,1),(.eq 12 false,3),(.eq 15 false,1),(.eq 16 false,1),(.eq 17 false,1),(.eq 18 false,2),(.eq 19 false,2),(.eq 21 false,1),(.eq 22 false,3),(.eq 23 false,10),(.eq 24 false,15),(.eq 25 false,16),(.eq 26 false,16),(.eq 27 false,17),(.eq 28 false,17),(.eq 29 false,18),(.eq 0 true,27),(.eq 1 true,4),(.eq 20 true,35)]=true := by decide +kernel
#print axioms checkedCase97
