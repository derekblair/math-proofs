import Haar319DirectTree
import Haar319OwnerMaps
namespace Haar319Row
set_option maxRecDepth 80000
set_option maxHeartbeats 0
theorem full_owner_4096_0 :
    let pre := (word 0).take 10
    let state := pre.foldl directPort (true, (⟨0,0,0,0,0,0,0⟩ : Row7))
    directTree fullShift fullSlot state pre.getLast! 0 12 = true := by decide +kernel
#print axioms full_owner_4096_0
end Haar319Row
