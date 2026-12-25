import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase142: check 15 4 7 5 [(.direct 38,2),(.direct 74,1),(.direct 140,2),(.direct 170,1),(.cycle 12 3,4),(.cycle 12 5,4),(.cycle 12 6,1),(.cycle 12 7,1),(.cycle 12 10,6),(.eq 2 false,16),(.eq 4 false,2),(.eq 5 false,1),(.eq 7 false,9),(.eq 8 false,7),(.eq 9 false,6),(.eq 10 false,7),(.eq 11 false,8),(.eq 12 false,8),(.eq 13 false,9),(.eq 15 false,8),(.eq 16 false,9),(.eq 17 false,11),(.eq 18 false,11),(.eq 19 false,11),(.eq 20 false,12),(.eq 21 false,12),(.eq 24 false,8),(.eq 25 false,13),(.eq 26 false,15),(.eq 27 false,16),(.eq 28 false,20),(.eq 29 false,21),(.eq 30 false,22),(.eq 31 false,23),(.eq 32 false,24),(.eq 33 false,24),(.eq 34 false,25),(.eq 0 true,62),(.eq 1 true,16),(.eq 22 true,45)]=true := by decide +kernel
#print axioms checkedCase142
