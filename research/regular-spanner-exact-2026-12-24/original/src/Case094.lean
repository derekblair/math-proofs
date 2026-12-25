import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase94: check 12 2 5 4 [(.direct 26,1),(.direct 50,6),(.direct 72,4),(.cycle 9 2,3),(.eq 2 false,46),(.eq 4 false,1),(.eq 5 false,29),(.eq 6 false,27),(.eq 7 false,21),(.eq 8 false,25),(.eq 9 false,27),(.eq 10 false,29),(.eq 12 false,21),(.eq 13 false,29),(.eq 14 false,33),(.eq 15 false,36),(.eq 18 false,1),(.eq 19 false,2),(.eq 20 false,20),(.eq 21 false,22),(.eq 22 false,24),(.eq 23 false,28),(.eq 24 false,30),(.eq 25 false,32),(.eq 0 true,143),(.eq 1 true,46),(.eq 16 true,52)]=true := by decide +kernel
#print axioms checkedCase94
