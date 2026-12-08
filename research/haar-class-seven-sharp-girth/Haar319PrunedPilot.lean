import Haar319SuffixBounds
import Haar319OwnerMaps
namespace Haar319Row
set_option maxRecDepth 80000
set_option maxHeartbeats 0

def samplePrefix : List Nat := (word 0).take 10

theorem prunedPilot0 :
    let state := samplePrefix.foldl chargedPort chargedInit
    prunedSelected fullShift fullSlot state samplePrefix.getLast! 0 12 = true := by
  decide +kernel

theorem prunedPilot0_sound :
    let state := samplePrefix.foldl chargedPort chargedInit
    selectedDirect fullShift fullSlot state samplePrefix.getLast! 0 12 = true := by
  dsimp only
  rw [← prunedPrefix_eq fullShift fullSlot samplePrefix samplePrefix.getLast! 0 12
    (by decide +kernel) (by decide) (by decide +kernel)]
  exact prunedPilot0

#print axioms prunedPilot0
#print axioms prunedPilot0_sound
end Haar319Row
