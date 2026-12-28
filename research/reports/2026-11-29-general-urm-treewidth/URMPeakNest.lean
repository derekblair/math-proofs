import URMPeakTrip
import URMInsideSetup

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory
open KeyBits Linker.Producer
variable {b : ℕ} (a : Head) (ha : a.live.length = b)

def unaryCut (i : ℕ) (bs xs : List Bool) :=
  cells a + tripCut 0 (preparedSingle a i) bs xs

/-- While the left side is idle or scanning outward, the right tape
and slots are parked. For each deposited left key use the whole inner
pass again. Feeder.metered_eq gives exactly the same right input back.
The current left copy stays in the enclosing passCut charge. -/
def nestedCut (i j : ℕ) (bs cs xs ys : List Bool) :=
  cells a + tripCut (cs.length+ys.length)
    (fun k => tripCut 0 (preparedPair a i j k) cs ys) bs xs

include ha in
theorem unaryCut_le (i : ℕ) (us : List (Program.State b))
    (hu : ∀ u ∈ us, Good u) (len : us.length ≤ states b) (xs : List Bool) :
    unaryCut a i (Frame.marks b) (TableTape.pack us ++ xs) ≤
      cells a+xs.length+tableLimit b+loadLimit b := by
  have tr := tripCut_le 0 (loadLimit b) (preparedSingle a i) us hu (Nat.zero_le _)
    (fun u h => preparedSingle_le a ha i u (hu u h)) xs
  have size := frameLimit_le us hu len xs
  unfold unaryCut
  omega

include ha in
theorem nestedCut_le (i j : ℕ) (us vs : List (Program.State b))
    (hu : ∀ u ∈ us, Good u) (hv : ∀ v ∈ vs, Good v)
    (lu : us.length ≤ states b) (lv : vs.length ≤ states b) (xs ys : List Bool) :
    nestedCut a i j (Frame.marks b) (Frame.marks b)
        (TableTape.pack us ++ xs) (TableTape.pack vs ++ ys) ≤
      cells a+xs.length+ys.length+2*(tableLimit b+loadLimit b)+1 := by
  let Y := TableTape.pack vs ++ ys
  let inner := fun k => tripCut 0 (preparedPair a i j k) (Frame.marks b) Y
  let r := frameLimit b Y.length + (2*loadLimit b+1)
  have parked : (Frame.marks b).length+Y.length ≤ r :=
    (frameLimit_live vs ys).trans (Nat.le_add_right _ _)
  have visit (u : Program.State b) (h : u ∈ us) : inner (encodeKey u) ≤ r :=
    tripCut_le 0 (2*loadLimit b+1) (preparedPair a i j (encodeKey u)) vs hv (Nat.zero_le _)
      (fun v g => preparedPair_le a ha i j u v (hu u h) (hv v g)) ys
  have tr := tripCut_le _ r inner us hu parked visit xs
  have left := frameLimit_le us hu lu xs
  have right := frameLimit_le vs hv lv ys
  simp only [nestedCut,inner,r,Y] at tr ⊢
  omega

include ha in
/-- Direct instances at producer child tables, including empty ones. -/
theorem children (m i j : ℕ) (l r : Tree b) (xs ys : List Bool) :
    let x := TableTape.pack (keys m l) ++ xs
    let y := TableTape.pack (keys m r) ++ ys
    unaryCut a i (Frame.marks b) x ≤ cells a+xs.length+tableLimit b+loadLimit b ∧
    nestedCut a i j (Frame.marks b) (Frame.marks b) x y ≤
      cells a+xs.length+ys.length+2*(tableLimit b+loadLimit b)+1 :=
  ⟨unaryCut_le a ha i _ (rows_good m l) (rows_length m l) xs,
    nestedCut_le a ha i j _ _ (rows_good m l) (rows_good m r)
      (rows_length m l) (rows_length m r) xs ys⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.unaryCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.nestedCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.children
