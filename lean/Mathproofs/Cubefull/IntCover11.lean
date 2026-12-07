import Mathproofs.Cubefull.IntTree
import Mathproofs.Cubefull.IntBatch025

namespace CubefullSearch.IntBox.IntCover11

def rootRows : Rows := [⟨3, 4, 5, 0, 0, 0, -1⟩, ⟨0, 0, 0, 3, 4, 5, -1⟩, ⟨-1000, -1000, -1000, 0, 0, 0, 247⟩, ⟨0, 0, 0, -1000, -1000, -1000, 247⟩, ⟨0, -1000, -1000, 0, -1000, -1000, 247⟩, ⟨-1000, -3000, -1000, -1000, -3000, -1000, 741⟩, ⟨-1000, -1000, -3000, -1000, -1000, -3000, 741⟩, ⟨1, 0, -1, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, -1, 0⟩, ⟨0, 0, 0, 0, 1, -1, 0⟩, ⟨2000, 3000, 0, -1000, -1000, -1000, 247⟩, ⟨-1000, -1000, -1000, 2000, 3000, 0, 247⟩, ⟨-1, 0, 0, -1, 0, 0, 0⟩, ⟨3, 0, 0, 3, 0, 0, -2⟩, ⟨0, -1, 0, 0, -1, 0, 0⟩, ⟨0, 2, 0, 0, 2, 0, -1⟩, ⟨0, 0, -1, 0, 0, -1, 0⟩, ⟨0, 0, 5, 0, 0, 5, -2⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def payload : IntTree :=
  .leaf ((IntBatch025.payload[49]?).getD [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked : checkTree 1 payload rootRows = true := by decide +kernel

theorem certified (x : Fin 6 → ℚ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hp : holds rootRows x) (hr : required 1 payload x) : False :=
  tree_sound 1 payload rootRows x checked hx hp hr

end CubefullSearch.IntBox.IntCover11

#print axioms CubefullSearch.IntBox.IntCover11.certified
