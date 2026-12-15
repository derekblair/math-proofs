import Wheel7Block0
import Wheel7Block1
import Wheel7Block2
import Wheel7Block3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace EGWheel.Center7
open EGWheel
theorem chunks (a b : Label) : ((words 5).all fun w => cert 7 (a::b::w)) = true := by
  rcases everyLabel a with rfl | rfl | rfl | rfl <;>
    rcases everyLabel b with rfl | rfl | rfl | rfl
  · exact block00
  · exact block01
  · exact block02
  · exact block03
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block30
  · exact block31
  · exact block32
  · exact block33

theorem chargeBound (w : Word) (hlen : w.length = 7)
    (hrim : noForbiddenRim w) (hcenter : noForbiddenCentral w) :
    charge 7 w ≤ -6 := by
  exact sound (coveredLength chunks hlen) ((rimBad_iff w).mpr hrim)
    ((centralBad_iff w).mpr hcenter)

#print axioms chargeBound
end EGWheel.Center7
