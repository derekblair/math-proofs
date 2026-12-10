import Haar319SelectedTree
import Haar319OwnerMaps
namespace Haar319Row
set_option maxRecDepth 80000
set_option maxHeartbeats 0

theorem chargedPilot0 :
    let pre := (word 0).take 10
    let state := pre.foldl chargedPort chargedInit
    selectedDirect fullShift fullSlot state pre.getLast! 0 12 = true := by
  decide +kernel

#print axioms chargedPilot0
end Haar319Row
