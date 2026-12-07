import Mathproofs.Cubefull.SemanticTree
import Mathproofs.Cubefull.IntCover06

namespace CubefullSearch.IntBox.SemanticRoot06

open RealFixture

def cost4 : CostSpec := ⟨c,a,a1,a2,b,b1,b2,3/14,4/14,247/1000⟩
def cost5 : CostSpec := ⟨b,a,a1,a2,c,⟨0,0,1,0,0,0,0⟩,
  ⟨0,0,0,0,0,1,0⟩,3/16,5/16,247/1000⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def payload : SemanticTree :=
  .cut ⟨3, 0, 0, 3, 0, 0, -1⟩
  (.cut ⟨0, 4, 0, 0, 4, 0, -1⟩
    (.choose false ⟨false, 0, (1/4), ⟨-1, 0, 0, -1, 0, 0, 0⟩, ⟨0, 4, 0, 0, 4, 0, -1⟩, 1, 4⟩ [
      (.left 0, ⟨-9625, 0, -24000, -9625, 0, -24000, 5928⟩, 24000, .leaf ((IntBatch016.payload[56]?).getD [])),
      (.left 1, ⟨-3125, 0, -6000, -1125, 0, -6000, 1482⟩, 6000, .leaf ((IntBatch016.payload[57]?).getD [])),
      (.left 2, ⟨-1125, 0, -6000, -3125, 0, -6000, 1482⟩, 6000, .leaf ((IntBatch016.payload[58]?).getD [])),
      (.right 0, ⟨-5625, -4000, -24000, -5625, -4000, -24000, 5928⟩, 24000, .leaf ((IntBatch016.payload[59]?).getD [])),
      (.right 1, ⟨-1125, -2000, -6000, -1125, 0, -6000, 1482⟩, 6000, .leaf ((IntBatch016.payload[60]?).getD [])),
      (.right 2, ⟨-1125, 0, -6000, -1125, -2000, -6000, 1482⟩, 6000, .leaf ((IntBatch016.payload[61]?).getD [])),
      (.cross 0 0, ⟨-35625, -16000, -112000, -35625, -16000, -112000, 27664⟩, 112000, .leaf ((IntBatch016.payload[62]?).getD [])),
      (.cross 0 1, ⟨-31125, -32000, -112000, -31125, 0, -112000, 27664⟩, 112000, .leaf ((IntBatch016.payload[63]?).getD [])),
      (.cross 0 2, ⟨-31125, 0, -112000, -31125, -32000, -112000, 27664⟩, 112000, .leaf ((IntBatch017.payload[0]?).getD [])),
      (.cross 1 0, ⟨-22125, -8000, -56000, -10125, -8000, -56000, 13832⟩, 56000, .leaf ((IntBatch017.payload[1]?).getD [])),
      (.cross 1 1, ⟨-19875, -16000, -56000, -7875, 0, -56000, 13832⟩, 56000, .leaf ((IntBatch017.payload[2]?).getD [])),
      (.cross 1 2, ⟨-19875, 0, -56000, -7875, -16000, -56000, 13832⟩, 56000, .leaf ((IntBatch017.payload[3]?).getD [])),
      (.cross 2 0, ⟨-10125, -8000, -56000, -22125, -8000, -56000, 13832⟩, 56000, .leaf ((IntBatch017.payload[4]?).getD [])),
      (.cross 2 1, ⟨-7875, -16000, -56000, -19875, 0, -56000, 13832⟩, 56000, .leaf ((IntBatch017.payload[5]?).getD [])),
      (.cross 2 2, ⟨-7875, 0, -56000, -19875, -16000, -56000, 13832⟩, 56000, .leaf ((IntBatch017.payload[6]?).getD []))
    ])
    (.choose false ⟨false, 0, (1/2), ⟨-1, 0, 0, -1, 0, 0, 0⟩, ⟨0, 2, 0, 0, 2, 0, -1⟩, 1, 2⟩ [
      (.left 0, ⟨-7625, 0, -12000, -7625, 0, -12000, 2964⟩, 12000, .leaf ((IntBatch017.payload[7]?).getD [])),
      (.left 1, ⟨-2125, 0, -3000, -1125, 0, -3000, 741⟩, 3000, .leaf ((IntBatch017.payload[8]?).getD [])),
      (.left 2, ⟨-1125, 0, -3000, -2125, 0, -3000, 741⟩, 3000, .leaf ((IntBatch017.payload[9]?).getD [])),
      (.right 0, ⟨-5625, -2000, -12000, -5625, -2000, -12000, 2964⟩, 12000, .leaf ((IntBatch017.payload[10]?).getD [])),
      (.right 1, ⟨-1125, -1000, -3000, -1125, 0, -3000, 741⟩, 3000, .leaf ((IntBatch017.payload[11]?).getD [])),
      (.right 2, ⟨-1125, 0, -3000, -1125, -1000, -3000, 741⟩, 3000, .leaf ((IntBatch017.payload[12]?).getD [])),
      (.cross 0 0, ⟨-29625, -8000, -56000, -29625, -8000, -56000, 13832⟩, 56000, .leaf ((IntBatch017.payload[13]?).getD [])),
      (.cross 0 1, ⟨-25125, -16000, -56000, -25125, 0, -56000, 13832⟩, 56000, .leaf ((IntBatch017.payload[14]?).getD [])),
      (.cross 0 2, ⟨-25125, 0, -56000, -25125, -16000, -56000, 13832⟩, 56000, .leaf ((IntBatch017.payload[15]?).getD [])),
      (.cross 1 0, ⟨-16125, -4000, -28000, -10125, -4000, -28000, 6916⟩, 28000, .leaf ((IntBatch017.payload[16]?).getD [])),
      (.cross 1 1, ⟨-13875, -8000, -28000, -7875, 0, -28000, 6916⟩, 28000, .leaf ((IntBatch017.payload[17]?).getD [])),
      (.cross 1 2, ⟨-13875, 0, -28000, -7875, -8000, -28000, 6916⟩, 28000, .leaf ((IntBatch017.payload[18]?).getD [])),
      (.cross 2 0, ⟨-10125, -4000, -28000, -16125, -4000, -28000, 6916⟩, 28000, .leaf ((IntBatch017.payload[19]?).getD [])),
      (.cross 2 1, ⟨-7875, -8000, -28000, -13875, 0, -28000, 6916⟩, 28000, .leaf ((IntBatch017.payload[20]?).getD [])),
      (.cross 2 2, ⟨-7875, 0, -28000, -13875, -8000, -28000, 6916⟩, 28000, .leaf ((IntBatch017.payload[21]?).getD []))
    ]))
  (.leaf ((IntBatch017.payload[22]?).getD []))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem checked : payload.check cost4 cost5 4 IntCover06.rootRows = true := by decide +kernel

theorem no_two_failed (x : Fin 6 → ℚ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hp : holds IntCover06.rootRows x)
    (bad₄ : cost4.failed x) (bad₅ : cost5.failed x) : False :=
  SemanticTree.sound cost4 cost5 (by norm_num [CostSpec.valid,cost4])
    (by norm_num [CostSpec.valid,cost5]) x hx bad₄ bad₅ 4 payload
    IntCover06.rootRows checked hp

end CubefullSearch.IntBox.SemanticRoot06

#print axioms CubefullSearch.IntBox.SemanticRoot06.no_two_failed
