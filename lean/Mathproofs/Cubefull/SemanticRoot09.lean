import Mathproofs.Cubefull.SemanticTree
import Mathproofs.Cubefull.IntCover09

namespace CubefullSearch.IntBox.SemanticRoot09

open RealFixture

def cost4 : CostSpec := ⟨c,a,a1,a2,b,b1,b2,3/14,4/14,247/1000⟩
def cost5 : CostSpec := ⟨b,a,a1,a2,c,⟨0,0,1,0,0,0,0⟩,
  ⟨0,0,0,0,0,1,0⟩,3/16,5/16,247/1000⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def payload : SemanticTree :=
  .leaf ((IntBatch024.payload[32]?).getD [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem checked : payload.check cost4 cost5 1 IntCover09.rootRows = true := by decide +kernel

theorem no_two_failed (x : Fin 6 → ℚ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hp : holds IntCover09.rootRows x)
    (bad₄ : cost4.failed x) (bad₅ : cost5.failed x) : False :=
  SemanticTree.sound cost4 cost5 (by norm_num [CostSpec.valid,cost4])
    (by norm_num [CostSpec.valid,cost5]) x hx bad₄ bad₅ 1 payload
    IntCover09.rootRows checked hp

end CubefullSearch.IntBox.SemanticRoot09

#print axioms CubefullSearch.IntBox.SemanticRoot09.no_two_failed
