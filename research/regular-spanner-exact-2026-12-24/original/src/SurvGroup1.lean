import ResidueTableBase
import Case011
import Case012
import Case013
import Case014
import Case017
import Case018
import Case019
import Case020
import Case021
import Case025
namespace ResidueTable
def surv1 : List CertRecord := [((6,4,1,3),[(.direct 18,2),(.cycle 4 5,6),(.eq 2 false,9),(.eq 4 false,3),(.eq 7 false,4),(.eq 8 false,6),(.eq 9 false,6),(.eq 10 false,6),(.eq 11 false,6),(.eq 14 false,3),(.eq 15 false,5),(.eq 16 false,6),(.eq 17 false,12),(.eq 18 false,12),(.eq 0 true,30),(.eq 1 true,9),(.eq 12 true,17)]),
((6,5,3,1),[(.direct 16,2),(.direct 30,2),(.cycle 4 3,6),(.cycle 4 4,4),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 7 false,3),(.eq 8 false,2),(.eq 9 false,2),(.eq 10 false,2),(.eq 13 false,3),(.eq 14 false,8),(.eq 15 false,9),(.eq 16 false,12),(.eq 0 true,22),(.eq 1 true,6),(.eq 11 true,24)]),
((6,5,2,2),[(.direct 18,2),(.direct 34,2),(.cycle 4 3,6),(.cycle 4 4,4),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 7 false,3),(.eq 8 false,2),(.eq 9 false,2),(.eq 10 false,2),(.eq 11 false,3),(.eq 14 false,3),(.eq 15 false,8),(.eq 16 false,9),(.eq 17 false,12),(.eq 18 false,13),(.eq 0 true,22),(.eq 1 true,6),(.eq 12 true,22)]),
((6,5,1,3),[(.direct 20,2),(.direct 38,2),(.cycle 4 3,6),(.cycle 4 4,4),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 7 false,3),(.eq 8 false,2),(.eq 9 false,2),(.eq 10 false,2),(.eq 11 false,3),(.eq 12 false,3),(.eq 15 false,3),(.eq 16 false,8),(.eq 17 false,9),(.eq 18 false,12),(.eq 19 false,13),(.eq 20 false,13),(.eq 0 true,22),(.eq 1 true,6),(.eq 13 true,21)]),
((7,2,2,3),[(.direct 16,1),(.cycle 5 2,6),(.eq 2 false,6),(.eq 4 false,1),(.eq 6 false,1),(.eq 9 false,2),(.eq 10 false,3),(.eq 13 false,3),(.eq 14 false,5),(.eq 15 false,6),(.eq 16 false,7),(.eq 0 true,17),(.eq 1 true,6),(.eq 11 true,12)]),
((7,2,1,4),[(.direct 18,1),(.cycle 5 2,6),(.eq 2 false,6),(.eq 4 false,1),(.eq 6 false,1),(.eq 9 false,2),(.eq 10 false,3),(.eq 11 false,3),(.eq 14 false,3),(.eq 15 false,5),(.eq 16 false,6),(.eq 17 false,7),(.eq 0 true,17),(.eq 1 true,6),(.eq 12 true,12)]),
((7,4,3,2),[(.direct 18,2),(.direct 34,1),(.direct 48,1),(.cycle 5 3,8),(.cycle 5 4,2),(.eq 2 false,4),(.eq 4 false,2),(.eq 6 false,1),(.eq 7 false,1),(.eq 8 false,2),(.eq 11 false,1),(.eq 13 false,1),(.eq 14 false,2),(.eq 15 false,8),(.eq 16 false,8),(.eq 17 false,9),(.eq 0 true,15),(.eq 1 true,3),(.eq 12 true,18)]),
((7,4,2,3),[(.direct 20,2),(.direct 38,1),(.direct 54,1),(.cycle 5 3,8),(.cycle 5 4,2),(.eq 2 false,4),(.eq 4 false,2),(.eq 6 false,1),(.eq 7 false,1),(.eq 8 false,2),(.eq 11 false,1),(.eq 12 false,1),(.eq 14 false,1),(.eq 15 false,2),(.eq 16 false,8),(.eq 17 false,8),(.eq 18 false,9),(.eq 19 false,11),(.eq 0 true,15),(.eq 1 true,3),(.eq 13 true,18)]),
((7,4,1,4),[(.direct 22,2),(.direct 42,1),(.direct 60,1),(.cycle 5 3,8),(.cycle 5 4,2),(.eq 2 false,4),(.eq 4 false,2),(.eq 6 false,1),(.eq 7 false,1),(.eq 8 false,2),(.eq 11 false,1),(.eq 12 false,1),(.eq 13 false,2),(.eq 15 false,1),(.eq 16 false,2),(.eq 17 false,8),(.eq 18 false,8),(.eq 19 false,9),(.eq 20 false,11),(.eq 21 false,12),(.eq 0 true,15),(.eq 1 true,3),(.eq 14 true,18)]),
((8,2,3,3),[(.direct 18,2),(.direct 34,2),(.cycle 6 3,10),(.eq 2 false,6),(.eq 4 false,2),(.eq 5 false,3),(.eq 7 false,1),(.eq 9 false,3),(.eq 11 false,2),(.eq 14 false,3),(.eq 15 false,8),(.eq 16 false,9),(.eq 17 false,10),(.eq 18 false,11),(.eq 0 true,20),(.eq 1 true,6),(.eq 12 true,19)])]
theorem surv1Pass : surv1.all valid=true := by
  simp only [surv1, List.all_cons, List.all_nil, valid, checkedCase11, checkedCase12, checkedCase13, checkedCase14, checkedCase17, checkedCase18, checkedCase19, checkedCase20, checkedCase21, checkedCase25, Bool.and_true]
#print axioms surv1Pass
end ResidueTable
