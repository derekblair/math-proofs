import Mathproofs.Cubefull.IntTree
import Mathproofs.Cubefull.IntBatch016
import Mathproofs.Cubefull.IntBatch017

namespace CubefullSearch.IntBox.IntCover06

def rootRows : Rows := [⟨3, 4, 5, 0, 0, 0, -1⟩, ⟨0, 0, 0, 3, 4, 5, -1⟩, ⟨-1000, -1000, -1000, 0, 0, 0, 247⟩, ⟨0, 0, 0, -1000, -1000, -1000, 247⟩, ⟨0, -1000, -1000, 0, -1000, -1000, 247⟩, ⟨-1000, -3000, -1000, -1000, -3000, -1000, 741⟩, ⟨-1000, -1000, -3000, -1000, -1000, -3000, 741⟩, ⟨1, -1, 0, 0, 0, 0, 0⟩, ⟨0, -1, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, -1, 0, 0⟩, ⟨0, 0, 0, 0, -1, 1, 0⟩, ⟨-1000, 0, -1000, -1000, 0, -1000, 247⟩, ⟨-1, 0, 0, -1, 0, 0, 0⟩, ⟨3, 0, 0, 3, 0, 0, -2⟩, ⟨0, -1, 0, 0, -1, 0, 0⟩, ⟨0, 2, 0, 0, 2, 0, -1⟩, ⟨0, 0, -1, 0, 0, -1, 0⟩, ⟨0, 0, 5, 0, 0, 5, -2⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def payload : IntTree :=
  .cut ⟨3, 0, 0, 3, 0, 0, -1⟩
  (.cut ⟨0, 4, 0, 0, 4, 0, -1⟩
    (.choose [
      ([⟨-9625, 0, -24000, -9625, 0, -24000, 5928⟩], .leaf ((IntBatch016.payload[56]?).getD [])),
      ([⟨-3125, 0, -6000, -1125, 0, -6000, 1482⟩], .leaf ((IntBatch016.payload[57]?).getD [])),
      ([⟨-1125, 0, -6000, -3125, 0, -6000, 1482⟩], .leaf ((IntBatch016.payload[58]?).getD [])),
      ([⟨-5625, -4000, -24000, -5625, -4000, -24000, 5928⟩], .leaf ((IntBatch016.payload[59]?).getD [])),
      ([⟨-1125, -2000, -6000, -1125, 0, -6000, 1482⟩], .leaf ((IntBatch016.payload[60]?).getD [])),
      ([⟨-1125, 0, -6000, -1125, -2000, -6000, 1482⟩], .leaf ((IntBatch016.payload[61]?).getD [])),
      ([⟨-35625, -16000, -112000, -35625, -16000, -112000, 27664⟩], .leaf ((IntBatch016.payload[62]?).getD [])),
      ([⟨-31125, -32000, -112000, -31125, 0, -112000, 27664⟩], .leaf ((IntBatch016.payload[63]?).getD [])),
      ([⟨-31125, 0, -112000, -31125, -32000, -112000, 27664⟩], .leaf ((IntBatch017.payload[0]?).getD [])),
      ([⟨-22125, -8000, -56000, -10125, -8000, -56000, 13832⟩], .leaf ((IntBatch017.payload[1]?).getD [])),
      ([⟨-19875, -16000, -56000, -7875, 0, -56000, 13832⟩], .leaf ((IntBatch017.payload[2]?).getD [])),
      ([⟨-19875, 0, -56000, -7875, -16000, -56000, 13832⟩], .leaf ((IntBatch017.payload[3]?).getD [])),
      ([⟨-10125, -8000, -56000, -22125, -8000, -56000, 13832⟩], .leaf ((IntBatch017.payload[4]?).getD [])),
      ([⟨-7875, -16000, -56000, -19875, 0, -56000, 13832⟩], .leaf ((IntBatch017.payload[5]?).getD [])),
      ([⟨-7875, 0, -56000, -19875, -16000, -56000, 13832⟩], .leaf ((IntBatch017.payload[6]?).getD []))
    ])
    (.choose [
      ([⟨-7625, 0, -12000, -7625, 0, -12000, 2964⟩], .leaf ((IntBatch017.payload[7]?).getD [])),
      ([⟨-2125, 0, -3000, -1125, 0, -3000, 741⟩], .leaf ((IntBatch017.payload[8]?).getD [])),
      ([⟨-1125, 0, -3000, -2125, 0, -3000, 741⟩], .leaf ((IntBatch017.payload[9]?).getD [])),
      ([⟨-5625, -2000, -12000, -5625, -2000, -12000, 2964⟩], .leaf ((IntBatch017.payload[10]?).getD [])),
      ([⟨-1125, -1000, -3000, -1125, 0, -3000, 741⟩], .leaf ((IntBatch017.payload[11]?).getD [])),
      ([⟨-1125, 0, -3000, -1125, -1000, -3000, 741⟩], .leaf ((IntBatch017.payload[12]?).getD [])),
      ([⟨-29625, -8000, -56000, -29625, -8000, -56000, 13832⟩], .leaf ((IntBatch017.payload[13]?).getD [])),
      ([⟨-25125, -16000, -56000, -25125, 0, -56000, 13832⟩], .leaf ((IntBatch017.payload[14]?).getD [])),
      ([⟨-25125, 0, -56000, -25125, -16000, -56000, 13832⟩], .leaf ((IntBatch017.payload[15]?).getD [])),
      ([⟨-16125, -4000, -28000, -10125, -4000, -28000, 6916⟩], .leaf ((IntBatch017.payload[16]?).getD [])),
      ([⟨-13875, -8000, -28000, -7875, 0, -28000, 6916⟩], .leaf ((IntBatch017.payload[17]?).getD [])),
      ([⟨-13875, 0, -28000, -7875, -8000, -28000, 6916⟩], .leaf ((IntBatch017.payload[18]?).getD [])),
      ([⟨-10125, -4000, -28000, -16125, -4000, -28000, 6916⟩], .leaf ((IntBatch017.payload[19]?).getD [])),
      ([⟨-7875, -8000, -28000, -13875, 0, -28000, 6916⟩], .leaf ((IntBatch017.payload[20]?).getD [])),
      ([⟨-7875, 0, -28000, -13875, -8000, -28000, 6916⟩], .leaf ((IntBatch017.payload[21]?).getD []))
    ]))
  (.leaf ((IntBatch017.payload[22]?).getD []))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked : checkTree 4 payload rootRows = true := by decide +kernel

theorem certified (x : Fin 6 → ℚ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hp : holds rootRows x) (hr : required 4 payload x) : False :=
  tree_sound 4 payload rootRows x checked hx hp hr

end CubefullSearch.IntBox.IntCover06

#print axioms CubefullSearch.IntBox.IntCover06.certified
