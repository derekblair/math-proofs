import Mathproofs.Cubefull.SemanticTree
import Mathproofs.Cubefull.IntCover10

namespace CubefullSearch.IntBox.SemanticRoot10

open RealFixture

def cost4 : CostSpec := ⟨c,a,a1,a2,b,b1,b2,3/14,4/14,247/1000⟩
def cost5 : CostSpec := ⟨b,a,a1,a2,c,⟨0,0,1,0,0,0,0⟩,
  ⟨0,0,0,0,0,1,0⟩,3/16,5/16,247/1000⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def payload : SemanticTree :=
  .cut ⟨3, 0, 0, 3, 0, 0, -1⟩
  (.cut ⟨0, 4, 0, 0, 4, 0, -1⟩
    (.cut ⟨0, 0, 5, 0, 0, 5, -1⟩
      (.choose true ⟨false, 0, (1/5), ⟨-1, 0, 0, -1, 0, 0, 0⟩, ⟨0, 0, 5, 0, 0, 5, -1⟩, 1, 5⟩ [
        (.left 0, ⟨-2125, -6000, 0, -2125, -6000, 0, 1482⟩, 6000, .leaf ((IntBatch025.payload[31]?).getD [])),
        (.left 1, ⟨-1450, -3000, 0, -450, -3000, 0, 741⟩, 3000, .leaf ((IntBatch025.payload[32]?).getD [])),
        (.left 2, ⟨-450, -3000, 0, -1450, -3000, 0, 741⟩, 3000, .leaf ((IntBatch025.payload[33]?).getD [])),
        (.right 0, ⟨-1125, -6000, -1000, -1125, -6000, -1000, 1482⟩, 6000, .leaf ((IntBatch025.payload[34]?).getD [])),
        (.right 1, ⟨-450, -3000, -1000, -450, -3000, 0, 741⟩, 3000, .leaf ((IntBatch025.payload[35]?).getD [])),
        (.right 2, ⟨-450, -3000, 0, -450, -3000, -1000, 741⟩, 3000, .leaf ((IntBatch025.payload[36]?).getD [])),
        (.cross 0 0, ⟨-1050, -4000, -625, -1050, -4000, -625, 988⟩, 4000, .leaf ((IntBatch025.payload[37]?).getD [])),
        (.cross 0 1, ⟨-7275, -32000, -10000, -7275, -32000, 0, 7904⟩, 32000, .leaf ((IntBatch025.payload[38]?).getD [])),
        (.cross 0 2, ⟨-7275, -32000, 0, -7275, -32000, -10000, 7904⟩, 32000, .leaf ((IntBatch025.payload[39]?).getD [])),
        (.cross 1 0, ⟨-10725, -32000, -5000, -4725, -32000, -5000, 7904⟩, 32000, .leaf ((IntBatch025.payload[40]?).getD [])),
        (.cross 1 1, ⟨-600, -2000, -625, -225, -2000, 0, 494⟩, 2000, .leaf ((IntBatch025.payload[41]?).getD [])),
        (.cross 1 2, ⟨-600, -2000, 0, -225, -2000, -625, 494⟩, 2000, .leaf ((IntBatch025.payload[42]?).getD [])),
        (.cross 2 0, ⟨-4725, -32000, -5000, -10725, -32000, -5000, 7904⟩, 32000, .leaf ((IntBatch025.payload[43]?).getD [])),
        (.cross 2 1, ⟨-225, -2000, -625, -600, -2000, 0, 494⟩, 2000, .leaf ((IntBatch025.payload[44]?).getD [])),
        (.cross 2 2, ⟨-225, -2000, 0, -600, -2000, -625, 494⟩, 2000, .leaf ((IntBatch025.payload[45]?).getD []))
      ])
      (.leaf ((IntBatch025.payload[46]?).getD [])))
    (.leaf ((IntBatch025.payload[47]?).getD [])))
  (.leaf ((IntBatch025.payload[48]?).getD []))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem checked : payload.check cost4 cost5 5 IntCover10.rootRows = true := by decide +kernel

theorem no_two_failed (x : Fin 6 → ℚ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hp : holds IntCover10.rootRows x)
    (bad₄ : cost4.failed x) (bad₅ : cost5.failed x) : False :=
  SemanticTree.sound cost4 cost5 (by norm_num [CostSpec.valid,cost4])
    (by norm_num [CostSpec.valid,cost5]) x hx bad₄ bad₅ 5 payload
    IntCover10.rootRows checked hp

end CubefullSearch.IntBox.SemanticRoot10

#print axioms CubefullSearch.IntBox.SemanticRoot10.no_two_failed
