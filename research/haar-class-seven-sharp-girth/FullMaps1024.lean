import Haar319DirectTree
import Haar319OwnerMaps
namespace Haar319Row
set_option maxRecDepth 80000
set_option maxHeartbeats 0
theorem common_pilot_1 :
    let pre := (word 2101248).take 12
    let state := pre.foldl directPort (true, (⟨0,0,0,0,0,0,0⟩ : Row7))
    directTree fullShift fullSlot state pre.getLast! 2052 10 = true := by decide +kernel
#print axioms common_pilot_1
end Haar319Row
