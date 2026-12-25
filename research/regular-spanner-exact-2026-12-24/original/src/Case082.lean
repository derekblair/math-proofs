import ResidueFast
open ResidueFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedCase82: check 11 2 4 4 [(.direct 46,6),(.eq 2 false,63),(.eq 5 false,34),(.eq 6 false,25),(.eq 7 false,31),(.eq 8 false,36),(.eq 9 false,39),(.eq 11 false,31),(.eq 12 false,42),(.eq 13 false,47),(.eq 14 false,50),(.eq 19 false,22),(.eq 20 false,25),(.eq 21 false,31),(.eq 22 false,36),(.eq 23 false,39),(.eq 0 true,187),(.eq 1 true,63),(.eq 15 true,61)]=true := by decide +kernel
#print axioms checkedCase82
