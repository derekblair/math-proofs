
namespace C8Skeleton.ContactMask
open Ports Finset
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
def pilotG : Graph := [222, 221, 91, 7, 167, 16, 135, 83]
def pilotPaths : List (ContactPath 4) := [
  ⟨0,1,376709896⟩,
  ⟨0,2,645141256⟩,
  ⟨0,3,845627656⟩,
  ⟨0,4,1197617416⟩,
  ⟨0,5,1417027848⟩,
  ⟨0,6,1732391176⟩,
  ⟨0,7,1982075656⟩,
  ⟨1,2,645137176⟩,
  ⟨1,3,845627416⟩,
  ⟨1,4,1197617176⟩,
  ⟨1,5,1417027608⟩,
  ⟨1,6,1732390936⟩,
  ⟨1,7,1982071576⟩,
  ⟨2,3,828850216⟩,
  ⟨2,4,1197551656⟩,
  ⟨2,5,1417023528⟩,
  ⟨2,6,1732325416⟩,
  ⟨2,7,1981023016⟩,
  ⟨3,4,1197609016⟩,
  ⟨3,5,1411780664⟩,
  ⟨3,6,1732382776⟩,
  ⟨3,7,1982074936⟩,
  ⟨4,6,1729306696⟩,
  ⟨4,7,1982009416⟩,
  ⟨5,6,1647379544⟩,
  ⟨5,7,1981875288⟩,
  ⟨6,7,1948455016⟩
]
theorem pilotSound : ∀ p ∈ pilotPaths,
    cycleWitness (oneOutsideGraph pilotG p.left p.right) p.cycle = true := by
  have h : pilotPaths.all
      (fun p => cycleWitness (oneOutsideGraph pilotG p.left p.right) p.cycle) = true := by
    decide +kernel
  exact fun p hp => List.all_eq_true.mp h p hp

theorem pilotArithmetic : (insideCand (k := 4) pilotG).card +
      (∑ q : Fin 4, max (pairRoom pilotG 6 (pairedMaskBank pilotG 6 pilotPaths) (pairEnd q false))
        (max (pairRoom pilotG 6 (pairedMaskBank pilotG 6 pilotPaths) (pairEnd q true))
          (pairCross pilotG (pairedMaskBank pilotG 6 pilotPaths) q))) ≤ 23 := by
  decide +kernel
#print axioms pilotSound
#print axioms pilotArithmetic
end C8Skeleton.ContactMask
