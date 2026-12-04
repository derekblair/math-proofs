import Mathproofs.Cubefull.IntTree
import Mathproofs.Cubefull.IntBatch025

namespace CubefullSearch.IntBox.IntCover10

def rootRows : Rows := [⟨3, 4, 5, 0, 0, 0, -1⟩, ⟨0, 0, 0, 3, 4, 5, -1⟩, ⟨-1000, -1000, -1000, 0, 0, 0, 247⟩, ⟨0, 0, 0, -1000, -1000, -1000, 247⟩, ⟨0, -1000, -1000, 0, -1000, -1000, 247⟩, ⟨-1000, -3000, -1000, -1000, -3000, -1000, 741⟩, ⟨-1000, -1000, -3000, -1000, -1000, -3000, 741⟩, ⟨1, 0, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, 0, 1, -1, 0⟩, ⟨-1000, -1000, 0, -1000, -1000, 0, 247⟩, ⟨-1, 0, 0, -1, 0, 0, 0⟩, ⟨3, 0, 0, 3, 0, 0, -2⟩, ⟨0, -1, 0, 0, -1, 0, 0⟩, ⟨0, 2, 0, 0, 2, 0, -1⟩, ⟨0, 0, -1, 0, 0, -1, 0⟩, ⟨0, 0, 5, 0, 0, 5, -2⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def payload : IntTree :=
  .cut ⟨3, 0, 0, 3, 0, 0, -1⟩
  (.cut ⟨0, 4, 0, 0, 4, 0, -1⟩
    (.cut ⟨0, 0, 5, 0, 0, 5, -1⟩
      (.choose [
        ([⟨-2125, -6000, 0, -2125, -6000, 0, 1482⟩], .leaf ((IntBatch025.payload[31]?).getD [])),
        ([⟨-1450, -3000, 0, -450, -3000, 0, 741⟩], .leaf ((IntBatch025.payload[32]?).getD [])),
        ([⟨-450, -3000, 0, -1450, -3000, 0, 741⟩], .leaf ((IntBatch025.payload[33]?).getD [])),
        ([⟨-1125, -6000, -1000, -1125, -6000, -1000, 1482⟩], .leaf ((IntBatch025.payload[34]?).getD [])),
        ([⟨-450, -3000, -1000, -450, -3000, 0, 741⟩], .leaf ((IntBatch025.payload[35]?).getD [])),
        ([⟨-450, -3000, 0, -450, -3000, -1000, 741⟩], .leaf ((IntBatch025.payload[36]?).getD [])),
        ([⟨-1050, -4000, -625, -1050, -4000, -625, 988⟩], .leaf ((IntBatch025.payload[37]?).getD [])),
        ([⟨-7275, -32000, -10000, -7275, -32000, 0, 7904⟩], .leaf ((IntBatch025.payload[38]?).getD [])),
        ([⟨-7275, -32000, 0, -7275, -32000, -10000, 7904⟩], .leaf ((IntBatch025.payload[39]?).getD [])),
        ([⟨-10725, -32000, -5000, -4725, -32000, -5000, 7904⟩], .leaf ((IntBatch025.payload[40]?).getD [])),
        ([⟨-600, -2000, -625, -225, -2000, 0, 494⟩], .leaf ((IntBatch025.payload[41]?).getD [])),
        ([⟨-600, -2000, 0, -225, -2000, -625, 494⟩], .leaf ((IntBatch025.payload[42]?).getD [])),
        ([⟨-4725, -32000, -5000, -10725, -32000, -5000, 7904⟩], .leaf ((IntBatch025.payload[43]?).getD [])),
        ([⟨-225, -2000, -625, -600, -2000, 0, 494⟩], .leaf ((IntBatch025.payload[44]?).getD [])),
        ([⟨-225, -2000, 0, -600, -2000, -625, 494⟩], .leaf ((IntBatch025.payload[45]?).getD []))
      ])
      (.leaf ((IntBatch025.payload[46]?).getD [])))
    (.leaf ((IntBatch025.payload[47]?).getD [])))
  (.leaf ((IntBatch025.payload[48]?).getD []))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked : checkTree 5 payload rootRows = true := by decide +kernel

theorem certified (x : Fin 6 → ℚ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hp : holds rootRows x) (hr : required 5 payload x) : False :=
  tree_sound 5 payload rootRows x checked hx hp hr

end CubefullSearch.IntBox.IntCover10

#print axioms CubefullSearch.IntBox.IntCover10.certified
