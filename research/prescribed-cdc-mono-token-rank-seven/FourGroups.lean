import Std

namespace FourGroupProjection

def exceptional : List Nat := [7,11,13,14]
def shifts : List Nat := [0,3,5,6,9,10,12,15]

theorem sole_bad_offset :
    shifts.all (fun t =>
      (exceptional.any (fun v => exceptional.contains (v ^^^ t))) == (t != 15)) = true :=
  by native_decide

end FourGroupProjection
