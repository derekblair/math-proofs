import ResidueTableBase
import Case000
import Case001
import Case003
import Case004
import Case005
import Case006
import Case007
import Case008
import Case009
import Case010
namespace ResidueTable
def surv0 : List CertRecord := [((4,2,1,2),[(.direct 10,2),(.cycle 3 2,6),(.cycle 3 3,2),(.eq 2 false,6),(.eq 4 false,2),(.eq 7 false,1),(.eq 10 false,4),(.eq 11 false,6),(.eq 0 true,14),(.eq 1 true,6),(.eq 8 true,10)]),
((4,3,1,2),[(.direct 12,2),(.cycle 3 3,8),(.eq 2 false,6),(.eq 4 false,2),(.eq 6 false,3),(.eq 7 false,1),(.eq 8 false,2),(.eq 11 false,3),(.eq 12 false,6),(.eq 13 false,10),(.eq 0 true,16),(.eq 1 true,6),(.eq 9 true,12)]),
((5,2,1,2),[(.cycle 3 2,6),(.eq 2 false,12),(.eq 6 false,3),(.eq 7 false,6),(.eq 10 false,3),(.eq 11 false,6),(.eq 0 true,30),(.eq 1 true,12),(.eq 8 true,12)]),
((5,4,2,1),[(.direct 12,2),(.cycle 3 2,6),(.eq 2 false,9),(.eq 4 false,3),(.eq 6 false,1),(.eq 7 false,4),(.eq 8 false,5),(.eq 11 false,3),(.eq 12 false,5),(.eq 13 false,11),(.eq 0 true,28),(.eq 1 true,9),(.eq 9 true,22)]),
((5,4,1,2),[(.direct 14,2),(.cycle 3 2,6),(.eq 2 false,9),(.eq 4 false,3),(.eq 6 false,1),(.eq 7 false,4),(.eq 8 false,5),(.eq 9 false,6),(.eq 12 false,3),(.eq 13 false,5),(.eq 14 false,11),(.eq 15 false,12),(.eq 0 true,28),(.eq 1 true,9),(.eq 10 true,17)]),
((6,2,2,2),[(.direct 12,2),(.cycle 4 3,2),(.cycle 4 4,6),(.eq 2 false,7),(.eq 4 false,2),(.eq 7 false,3),(.eq 8 false,4),(.eq 11 false,3),(.eq 12 false,6),(.eq 13 false,8),(.eq 0 true,20),(.eq 1 true,7),(.eq 9 true,14)]),
((6,2,1,3),[(.direct 14,2),(.cycle 4 3,2),(.cycle 4 4,6),(.eq 2 false,7),(.eq 4 false,2),(.eq 7 false,3),(.eq 8 false,4),(.eq 9 false,3),(.eq 12 false,3),(.eq 13 false,6),(.eq 14 false,8),(.eq 0 true,20),(.eq 1 true,7),(.eq 10 true,14)]),
((6,3,2,2),[(.direct 14,1),(.direct 26,1),(.cycle 4 3,6),(.eq 2 false,3),(.eq 5 false,1),(.eq 6 false,1),(.eq 7 false,2),(.eq 9 false,1),(.eq 11 false,1),(.eq 12 false,2),(.eq 13 false,4),(.eq 14 false,5),(.eq 0 true,10),(.eq 1 true,2),(.eq 10 true,10)]),
((6,3,1,3),[(.direct 16,1),(.direct 30,1),(.cycle 4 3,6),(.eq 2 false,3),(.eq 5 false,1),(.eq 6 false,1),(.eq 7 false,2),(.eq 9 false,1),(.eq 10 false,1),(.eq 12 false,1),(.eq 13 false,2),(.eq 14 false,4),(.eq 15 false,5),(.eq 16 false,7),(.eq 0 true,10),(.eq 1 true,2),(.eq 11 true,10)]),
((6,4,2,2),[(.direct 16,2),(.cycle 4 5,6),(.eq 2 false,9),(.eq 4 false,3),(.eq 7 false,4),(.eq 8 false,6),(.eq 9 false,6),(.eq 10 false,6),(.eq 13 false,3),(.eq 14 false,5),(.eq 15 false,6),(.eq 16 false,12),(.eq 0 true,30),(.eq 1 true,9),(.eq 11 true,18)])]
theorem surv0Pass : surv0.all valid=true := by
  simp only [surv0, List.all_cons, List.all_nil, valid, checkedCase0, checkedCase1, checkedCase3, checkedCase4, checkedCase5, checkedCase6, checkedCase7, checkedCase8, checkedCase9, checkedCase10, Bool.and_true]
#print axioms surv0Pass
end ResidueTable
