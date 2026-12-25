import ResidueTableBase
import Case026
import Case027
import Case030
import Case031
import Case032
import Case033
import Case034
import Case035
import Case036
import Case042
namespace ResidueTable
def surv2 : List CertRecord := [((8,2,2,4),[(.direct 20,2),(.direct 38,2),(.cycle 6 3,10),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 7 false,1),(.eq 9 false,3),(.eq 11 false,2),(.eq 12 false,2),(.eq 15 false,3),(.eq 16 false,8),(.eq 17 false,9),(.eq 18 false,10),(.eq 19 false,11),(.eq 0 true,20),(.eq 1 true,6),(.eq 13 true,19)]),
((8,2,1,5),[(.direct 22,2),(.direct 42,2),(.cycle 6 3,10),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 7 false,1),(.eq 9 false,3),(.eq 11 false,2),(.eq 12 false,2),(.eq 13 false,3),(.eq 16 false,3),(.eq 17 false,8),(.eq 18 false,9),(.eq 19 false,10),(.eq 20 false,11),(.eq 0 true,20),(.eq 1 true,6),(.eq 14 true,19)]),
((8,4,3,3),[(.direct 22,1),(.direct 42,1),(.direct 60,1),(.cycle 6 3,8),(.eq 2 false,4),(.eq 5 false,1),(.eq 6 false,1),(.eq 8 false,1),(.eq 9 false,2),(.eq 11 false,1),(.eq 12 false,1),(.eq 13 false,2),(.eq 15 false,1),(.eq 16 false,2),(.eq 17 false,6),(.eq 18 false,7),(.eq 19 false,7),(.eq 20 false,8),(.eq 0 true,15),(.eq 1 true,3),(.eq 14 true,15)]),
((8,4,2,4),[(.direct 24,1),(.direct 46,1),(.direct 66,1),(.cycle 6 3,8),(.eq 2 false,4),(.eq 5 false,1),(.eq 6 false,1),(.eq 8 false,1),(.eq 9 false,2),(.eq 11 false,1),(.eq 12 false,1),(.eq 13 false,2),(.eq 14 false,2),(.eq 16 false,1),(.eq 17 false,2),(.eq 18 false,6),(.eq 19 false,7),(.eq 20 false,7),(.eq 21 false,8),(.eq 22 false,10),(.eq 0 true,15),(.eq 1 true,3),(.eq 15 true,15)]),
((8,4,1,5),[(.direct 26,1),(.direct 50,1),(.direct 72,1),(.cycle 6 3,8),(.eq 2 false,4),(.eq 5 false,1),(.eq 6 false,1),(.eq 8 false,1),(.eq 9 false,2),(.eq 11 false,1),(.eq 12 false,1),(.eq 13 false,2),(.eq 14 false,2),(.eq 15 false,2),(.eq 17 false,1),(.eq 18 false,2),(.eq 19 false,6),(.eq 20 false,7),(.eq 21 false,7),(.eq 22 false,8),(.eq 23 false,10),(.eq 24 false,10),(.eq 0 true,15),(.eq 1 true,3),(.eq 16 true,15)]),
((8,5,4,2),[(.direct 22,2),(.direct 42,2),(.direct 60,1),(.cycle 6 2,6),(.cycle 6 3,6),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 6 false,1),(.eq 11 false,1),(.eq 12 false,2),(.eq 13 false,3),(.eq 16 false,6),(.eq 17 false,10),(.eq 18 false,11),(.eq 19 false,11),(.eq 20 false,12),(.eq 0 true,24),(.eq 1 true,6),(.eq 14 true,24)]),
((8,5,3,3),[(.direct 24,2),(.direct 46,2),(.direct 66,1),(.cycle 6 2,6),(.cycle 6 3,6),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 6 false,1),(.eq 11 false,1),(.eq 12 false,2),(.eq 13 false,3),(.eq 14 false,3),(.eq 17 false,6),(.eq 18 false,10),(.eq 19 false,11),(.eq 20 false,11),(.eq 21 false,12),(.eq 22 false,15),(.eq 0 true,24),(.eq 1 true,6),(.eq 15 true,24)]),
((8,5,2,4),[(.direct 26,2),(.direct 50,2),(.direct 72,1),(.cycle 6 2,6),(.cycle 6 3,6),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 6 false,1),(.eq 11 false,1),(.eq 12 false,2),(.eq 13 false,3),(.eq 14 false,3),(.eq 15 false,3),(.eq 18 false,6),(.eq 19 false,10),(.eq 20 false,11),(.eq 21 false,11),(.eq 22 false,12),(.eq 23 false,15),(.eq 24 false,15),(.eq 0 true,24),(.eq 1 true,6),(.eq 16 true,24)]),
((8,5,1,5),[(.direct 28,2),(.direct 54,2),(.direct 78,1),(.cycle 6 2,6),(.cycle 6 3,6),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 6 false,1),(.eq 11 false,1),(.eq 12 false,2),(.eq 13 false,3),(.eq 14 false,3),(.eq 15 false,3),(.eq 16 false,4),(.eq 19 false,6),(.eq 20 false,10),(.eq 21 false,11),(.eq 22 false,11),(.eq 23 false,12),(.eq 24 false,15),(.eq 25 false,15),(.eq 26 false,16),(.eq 0 true,24),(.eq 1 true,6),(.eq 17 true,24)]),
((8,7,2,3),[(.direct 26,2),(.direct 50,2),(.direct 72,2),(.cycle 5 2,8),(.cycle 5 5,2),(.cycle 5 7,2),(.eq 2 false,8),(.eq 4 false,2),(.eq 5 false,3),(.eq 6 false,4),(.eq 9 false,2),(.eq 10 false,4),(.eq 11 false,4),(.eq 12 false,5),(.eq 13 false,5),(.eq 14 false,5),(.eq 15 false,5),(.eq 18 false,6),(.eq 19 false,10),(.eq 20 false,11),(.eq 21 false,12),(.eq 22 false,15),(.eq 23 false,17),(.eq 24 false,17),(.eq 25 false,17),(.eq 0 true,34),(.eq 1 true,8),(.eq 16 true,29)])]
theorem surv2Pass : surv2.all valid=true := by
  simp only [surv2, List.all_cons, List.all_nil, valid, checkedCase26, checkedCase27, checkedCase30, checkedCase31, checkedCase32, checkedCase33, checkedCase34, checkedCase35, checkedCase36, checkedCase42, Bool.and_true]
#print axioms surv2Pass
end ResidueTable
