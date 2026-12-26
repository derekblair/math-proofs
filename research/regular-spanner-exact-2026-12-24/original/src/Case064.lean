import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase64: check 10 4 4 3 [(.direct 24,2),(.direct 46,1),(.cycle 7 2,6),(.cycle 7 7,4),(.eq 2 false,8),(.eq 4 false,3),(.eq 5 false,1),(.eq 7 false,1),(.eq 8 false,2),(.eq 10 false,1),(.eq 11 false,3),(.eq 12 false,4),(.eq 13 false,5),(.eq 14 false,5),(.eq 17 false,5),(.eq 18 false,9),(.eq 19 false,9),(.eq 20 false,9),(.eq 21 false,11),(.eq 22 false,12),(.eq 0 true,31),(.eq 1 true,8),(.eq 6 true,1),(.eq 15 true,23)]=true := by decide +kernel
#print axioms checkedCase64
