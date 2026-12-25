import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase57: check 10 2 4 3 [(.direct 38,6),(.eq 2 false,59),(.eq 4 false,1),(.eq 5 false,32),(.eq 6 false,24),(.eq 7 false,30),(.eq 8 false,34),(.eq 10 false,29),(.eq 11 false,39),(.eq 12 false,44),(.eq 16 false,1),(.eq 17 false,20),(.eq 18 false,24),(.eq 19 false,30),(.eq 20 false,34),(.eq 0 true,172),(.eq 1 true,59),(.eq 13 true,54)]=true := by decide +kernel
#print axioms checkedCase57
