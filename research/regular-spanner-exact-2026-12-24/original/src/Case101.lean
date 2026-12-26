import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase101: check 12 7 4 5 [(.direct 38,2),(.direct 74,2),(.direct 108,1),(.cycle 9 3,4),(.cycle 9 4,6),(.cycle 9 5,8),(.eq 2 false,13),(.eq 4 false,1),(.eq 5 false,4),(.eq 6 false,2),(.eq 7 false,1),(.eq 8 false,2),(.eq 9 false,4),(.eq 10 false,5),(.eq 12 false,6),(.eq 13 false,7),(.eq 14 false,7),(.eq 15 false,6),(.eq 16 false,7),(.eq 17 false,8),(.eq 18 false,9),(.eq 19 false,9),(.eq 20 false,9),(.eq 21 false,10),(.eq 24 false,6),(.eq 25 false,11),(.eq 26 false,17),(.eq 27 false,18),(.eq 28 false,19),(.eq 29 false,20),(.eq 30 false,22),(.eq 31 false,23),(.eq 32 false,27),(.eq 33 false,28),(.eq 0 true,54),(.eq 1 true,13),(.eq 22 true,46)]=true := by decide +kernel
#print axioms checkedCase101
