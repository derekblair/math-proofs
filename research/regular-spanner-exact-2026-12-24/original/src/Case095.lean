import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase95: check 12 3 5 4 [(.direct 28,1),(.direct 78,1),(.cycle 9 4,6),(.eq 2 false,10),(.eq 4 false,1),(.eq 6 false,4),(.eq 7 false,3),(.eq 8 false,4),(.eq 9 false,5),(.eq 10 false,5),(.eq 12 false,5),(.eq 13 false,6),(.eq 14 false,6),(.eq 15 false,6),(.eq 16 false,7),(.eq 19 false,3),(.eq 20 false,5),(.eq 21 false,6),(.eq 22 false,8),(.eq 23 false,9),(.eq 24 false,10),(.eq 25 false,11),(.eq 26 false,11),(.eq 0 true,34),(.eq 1 true,10),(.eq 17 true,19)]=true := by decide +kernel
#print axioms checkedCase95
