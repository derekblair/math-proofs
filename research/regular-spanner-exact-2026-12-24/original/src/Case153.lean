import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase153: check 16 4 7 6 [(.direct 42,1),(.direct 82,1),(.direct 156,1),(.direct 190,1),(.cycle 13 3,10),(.eq 2 false,7),(.eq 5 false,2),(.eq 7 false,3),(.eq 8 false,4),(.eq 9 false,2),(.eq 10 false,2),(.eq 11 false,3),(.eq 12 false,3),(.eq 13 false,3),(.eq 14 false,4),(.eq 15 false,1),(.eq 16 false,4),(.eq 17 false,1),(.eq 18 false,3),(.eq 19 false,3),(.eq 20 false,4),(.eq 21 false,4),(.eq 22 false,5),(.eq 23 false,5),(.eq 25 false,1),(.eq 26 false,4),(.eq 27 false,8),(.eq 28 false,10),(.eq 29 false,9),(.eq 30 false,11),(.eq 31 false,12),(.eq 32 false,12),(.eq 33 false,12),(.eq 34 false,13),(.eq 35 false,13),(.eq 36 false,13),(.eq 37 false,14),(.eq 0 true,29),(.eq 1 true,6),(.eq 6 true,1),(.eq 24 true,25)]=true := by decide +kernel
#print axioms checkedCase153
