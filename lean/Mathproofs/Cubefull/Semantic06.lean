import Mathproofs.Cubefull.RationalRows
import Mathproofs.Cubefull.IntCover06

namespace CubefullSearch.IntBox

namespace SemanticChoice

/-- A terminal disjunction with an explicit orientation term and
positive integer clearing at each outgoing edge. -/
structure Entry where
  tag : Term
  row : Row
  denominator : ℕ
  cert : Witness

def tags : List Term :=
  [.left 0,.left 1,.left 2,.right 0,.right 1,.right 2,
   .cross 0 0,.cross 0 1,.cross 0 2,.cross 1 0,.cross 1 1,
   .cross 1 2,.cross 2 0,.cross 2 1,.cross 2 2]

theorem all_tags (i : Term) : i ∈ tags := by
  cases i with
  | left j => fin_cases j <;> simp [tags]
  | right j => fin_cases j <;> simp [tags]
  | cross j k => fin_cases j <;> fin_cases k <;> simp [tags]

def fullTags (xs : List Entry) : Bool :=
  tags.all (fun t => xs.any (fun e => decide (e.tag = t)))

def rowsMatch (f A a₁ a₂ G g₁ g₂ k : QRow) (α β R : ℚ) (xs : List Entry) : Bool :=
  xs.all (fun e => matchingRow e.row e.denominator
    (failedRow f A a₁ a₂ G g₁ g₂ k α β R e.tag))

def tree (xs : List Entry) : IntTree :=
  .choose (xs.map (fun e => ([e.row], .leaf e.cert)))

theorem required_of_failure
    (f A a₁ a₂ G g₁ g₂ k : QRow) (α β h R : ℚ) (xs : List Entry)
    (x : Fin 6 → ℚ) (fuel : ℕ)
    (all : fullTags xs = true)
    (rows : rowsMatch f A a₁ a₂ G g₁ g₂ k α β R xs = true)
    (hh : h ≤ k.eval x) (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α+β ≤ 1)
    (bad : ∃ i, R ≤ term (f.eval x) (A.eval x) (a₁.eval x) (a₂.eval x)
      (G.eval x) (g₁.eval x) (g₂.eval x) α β h i) :
    required (fuel+2) (tree xs) x := by
  obtain ⟨i,hi⟩ := bad
  have hn : xs.any (fun e => decide (e.tag = i)) = true :=
    List.all_eq_true.mp all i (all_tags i)
  obtain ⟨e,he,ht⟩ := List.any_eq_true.mp hn
  have htag : e.tag = i := of_decide_eq_true ht
  have hr : matchingRow e.row e.denominator
      (failedRow f A a₁ a₂ G g₁ g₂ k α β R e.tag) = true :=
    List.all_eq_true.mp rows e he
  have hrow : e.row.eval x ≤ 0 :=
    checkedRow_sound f A a₁ a₂ G g₁ g₂ k α β h R e.tag e.row e.denominator x
      hr hh ha hb hab (by simpa only [htag] using hi)
  exact ⟨([e.row], .leaf e.cert), List.mem_map.mpr ⟨e,he,rfl⟩,
    (by intro z hz; simpa only [List.mem_singleton.mp hz] using hrow), trivial⟩

end SemanticChoice

namespace Semantic06
open SemanticChoice RealFixture
def lowB : List Entry := [
  ⟨.left 0, ⟨-9625, 0, -24000, -9625, 0, -24000, 5928⟩, 24000, ((IntBatch016.payload[56]?).getD [])⟩,
  ⟨.left 1, ⟨-3125, 0, -6000, -1125, 0, -6000, 1482⟩, 6000, ((IntBatch016.payload[57]?).getD [])⟩,
  ⟨.left 2, ⟨-1125, 0, -6000, -3125, 0, -6000, 1482⟩, 6000, ((IntBatch016.payload[58]?).getD [])⟩,
  ⟨.right 0, ⟨-5625, -4000, -24000, -5625, -4000, -24000, 5928⟩, 24000, ((IntBatch016.payload[59]?).getD [])⟩,
  ⟨.right 1, ⟨-1125, -2000, -6000, -1125, 0, -6000, 1482⟩, 6000, ((IntBatch016.payload[60]?).getD [])⟩,
  ⟨.right 2, ⟨-1125, 0, -6000, -1125, -2000, -6000, 1482⟩, 6000, ((IntBatch016.payload[61]?).getD [])⟩,
  ⟨.cross 0 0, ⟨-35625, -16000, -112000, -35625, -16000, -112000, 27664⟩, 112000, ((IntBatch016.payload[62]?).getD [])⟩,
  ⟨.cross 0 1, ⟨-31125, -32000, -112000, -31125, 0, -112000, 27664⟩, 112000, ((IntBatch016.payload[63]?).getD [])⟩,
  ⟨.cross 0 2, ⟨-31125, 0, -112000, -31125, -32000, -112000, 27664⟩, 112000, ((IntBatch017.payload[0]?).getD [])⟩,
  ⟨.cross 1 0, ⟨-22125, -8000, -56000, -10125, -8000, -56000, 13832⟩, 56000, ((IntBatch017.payload[1]?).getD [])⟩,
  ⟨.cross 1 1, ⟨-19875, -16000, -56000, -7875, 0, -56000, 13832⟩, 56000, ((IntBatch017.payload[2]?).getD [])⟩,
  ⟨.cross 1 2, ⟨-19875, 0, -56000, -7875, -16000, -56000, 13832⟩, 56000, ((IntBatch017.payload[3]?).getD [])⟩,
  ⟨.cross 2 0, ⟨-10125, -8000, -56000, -22125, -8000, -56000, 13832⟩, 56000, ((IntBatch017.payload[4]?).getD [])⟩,
  ⟨.cross 2 1, ⟨-7875, -16000, -56000, -19875, 0, -56000, 13832⟩, 56000, ((IntBatch017.payload[5]?).getD [])⟩,
  ⟨.cross 2 2, ⟨-7875, 0, -56000, -19875, -16000, -56000, 13832⟩, 56000, ((IntBatch017.payload[6]?).getD [])⟩
]

def highB : List Entry := [
  ⟨.left 0, ⟨-7625, 0, -12000, -7625, 0, -12000, 2964⟩, 12000, ((IntBatch017.payload[7]?).getD [])⟩,
  ⟨.left 1, ⟨-2125, 0, -3000, -1125, 0, -3000, 741⟩, 3000, ((IntBatch017.payload[8]?).getD [])⟩,
  ⟨.left 2, ⟨-1125, 0, -3000, -2125, 0, -3000, 741⟩, 3000, ((IntBatch017.payload[9]?).getD [])⟩,
  ⟨.right 0, ⟨-5625, -2000, -12000, -5625, -2000, -12000, 2964⟩, 12000, ((IntBatch017.payload[10]?).getD [])⟩,
  ⟨.right 1, ⟨-1125, -1000, -3000, -1125, 0, -3000, 741⟩, 3000, ((IntBatch017.payload[11]?).getD [])⟩,
  ⟨.right 2, ⟨-1125, 0, -3000, -1125, -1000, -3000, 741⟩, 3000, ((IntBatch017.payload[12]?).getD [])⟩,
  ⟨.cross 0 0, ⟨-29625, -8000, -56000, -29625, -8000, -56000, 13832⟩, 56000, ((IntBatch017.payload[13]?).getD [])⟩,
  ⟨.cross 0 1, ⟨-25125, -16000, -56000, -25125, 0, -56000, 13832⟩, 56000, ((IntBatch017.payload[14]?).getD [])⟩,
  ⟨.cross 0 2, ⟨-25125, 0, -56000, -25125, -16000, -56000, 13832⟩, 56000, ((IntBatch017.payload[15]?).getD [])⟩,
  ⟨.cross 1 0, ⟨-16125, -4000, -28000, -10125, -4000, -28000, 6916⟩, 28000, ((IntBatch017.payload[16]?).getD [])⟩,
  ⟨.cross 1 1, ⟨-13875, -8000, -28000, -7875, 0, -28000, 6916⟩, 28000, ((IntBatch017.payload[17]?).getD [])⟩,
  ⟨.cross 1 2, ⟨-13875, 0, -28000, -7875, -8000, -28000, 6916⟩, 28000, ((IntBatch017.payload[18]?).getD [])⟩,
  ⟨.cross 2 0, ⟨-10125, -4000, -28000, -16125, -4000, -28000, 6916⟩, 28000, ((IntBatch017.payload[19]?).getD [])⟩,
  ⟨.cross 2 1, ⟨-7875, -8000, -28000, -13875, 0, -28000, 6916⟩, 28000, ((IntBatch017.payload[20]?).getD [])⟩,
  ⟨.cross 2 2, ⟨-7875, 0, -28000, -13875, -8000, -28000, 6916⟩, 28000, ((IntBatch017.payload[21]?).getD [])⟩
]

def planeLow : QRow := a.scale (9/32)

theorem tableLow_tags : fullTags lowB = true := by decide +kernel
theorem tableHigh_tags : fullTags highB = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem tableLow_rows :
    rowsMatch c a a1 a2 b b1 b2 planeLow (3/14) (4/14) (247/1000) lowB = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem tableHigh_rows :
    rowsMatch c a a1 a2 b b1 b2 plane (3/14) (4/14) (247/1000) highB = true := by decide +kernel

def acut : Row := ⟨3,0,0,3,0,0,-1⟩
def bcut : Row := ⟨0,4,0,0,4,0,-1⟩

theorem actual_shape : IntCover06.payload =
    .cut acut (.cut bcut (tree lowB) (tree highB)) (.leaf ((IntBatch017.payload[22]?).getD [])) :=
  rfl

/-- Discharges the orientation disjunctions of one actual root tree
using the true (3,4) height, rather than assuming `required`. -/
theorem certified_failure (x : Fin 6 → ℚ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (hp : holds IntCover06.rootRows x)
    (bad : ∃ i, 247/1000 ≤ term (c.eval x) (a.eval x) (a1.eval x) (a2.eval x)
      (b.eval x) (b1.eval x) (b2.eval x) (3/14) (4/14)
      ((9/8)*(a.eval x*b.eval x)) i) : False := by
  have ha : 0 ≤ a.eval x := by
    rw [a, QRow.eval_add]
    simpa [a1, a2, QRow.eval] using add_nonneg (hx 0).1 (hx 3).1
  have hb0 : b.eval x ≤ 1/2 := by
    have hr := hp ⟨0,2,0,0,2,0,-1⟩ (by simp [IntCover06.rootRows])
    simp [Row.eval] at hr
    rw [b, QRow.eval_add]
    simp [b1,b2,QRow.eval]
    linarith only [hr]
  apply IntCover06.certified x hx hp
  rw [actual_shape]
  change (if acut.eval x ≤ 0 then
      (if bcut.eval x ≤ 0 then required 2 (tree lowB) x else required 2 (tree highB) x)
    else True)
  by_cases haCut : acut.eval x ≤ 0
  · rw [if_pos haCut]
    by_cases hbCut : bcut.eval x ≤ 0
    · rw [if_pos hbCut]
      have hb : b.eval x ≤ 1/4 := by
        simp [bcut, Row.eval] at hbCut
        rw [b, QRow.eval_add]
        simp [b1,b2,QRow.eval]
        linarith only [hbCut]
      have hu : (9/8 : ℚ)*(a.eval x*b.eval x) ≤ planeLow.eval x := by
        rw [planeLow,QRow.eval_scale]
        have hh := h_plane_first (a.eval x) (b.eval x) 0 (1/4) ha hb
        convert hh using 1 <;> ring
      exact required_of_failure c a a1 a2 b b1 b2 planeLow (3/14) (4/14) _
        (247/1000) lowB x 0 tableLow_tags tableLow_rows hu
        (by norm_num) (by norm_num) (by norm_num) bad
    · rw [if_neg hbCut]
      have hu : (9/8 : ℚ)*(a.eval x*b.eval x) ≤ plane.eval x := by
        rw [plane,QRow.eval_scale]
        have hh := h_plane_first (a.eval x) (b.eval x) 0 (1/2) ha hb0
        convert hh using 1 <;> ring
      exact required_of_failure c a a1 a2 b b1 b2 plane (3/14) (4/14) _
        (247/1000) highB x 0 tableHigh_tags tableHigh_rows hu
        (by norm_num) (by norm_num) (by norm_num) bad
  · rw [if_neg haCut]
    trivial

end Semantic06
end CubefullSearch.IntBox

#print axioms CubefullSearch.IntBox.Semantic06.certified_failure
