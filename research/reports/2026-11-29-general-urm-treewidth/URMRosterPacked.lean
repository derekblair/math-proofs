import URMRosterPump
import URMFeedTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits Routing
open Stream.Returns (Head putBit getBit)

variable {b : ℕ} (u v : State b)

/-- The tag and mask reader and the loaded rank ports use the
same two records. Only the former starts from packed table heads.
Each proposal gets the bit from this inspection. -/
def joinOn (cached : Bool) (x : Bus (rowWidth b u.1 u.2.1)) (y : Bus (rowWidth b v.1 v.2.1)) :=
  let h := rowWidth b u.1 u.2.1
  let k := rowWidth b v.1 v.2.1
  let z := loadChild (concatenate x y) []
  let p := (Canon.layout b u.1 u.2.1).parse (front h k z.word)
  let q := (Canon.layout b v.1 v.2.1).parse (back h k z.word)
  let price := CodeGen.joinPrice b u.1 v.1 u.2.1 v.2.1
  addTraffic (z.writes+z.reads) (filterBits u.2.2.1 finSumFinEquiv.symm
    (fun r => bill price (joint b u.1 v.1 u.2.1 v.2.1 p q cached r))
    (join_room u.2.2 v.2.1))

def fromPair (cached : Bool) :=
  joinOn u v cached ((rowField b u.1 u.2.1).bits u.2.2) ((rowField b v.1 v.2.1).bits v.2.2)

theorem fromPair_eq :
    let p := Emit.Feed.rowPins u
    let q := Emit.Feed.rowPins v
    fromPair u v (Emit.report (Emit.run (Emit.entry p q))).ok =
      extraWork (binaryWork u.2.2 v.2.2) (joinInput u.2.2 v.2.2) := by
  let x := (rowField b u.1 u.2.1).bits u.2.2
  let y := (rowField b v.1 v.2.1).bits v.2.2
  have h := pump u.2.2.1 finSumFinEquiv.symm (RowJoin.orders u.2.2 v.2.2)
    (joinTest u.2.2 v.2.2) (joinTest_iff u.2.2 v.2.2) (join_room u.2.2 v.2.1)
    (joint b u.1 v.1 u.2.1 v.2.1 (Emit.Feed.rowPins u) (Emit.Feed.rowPins v)
      (Emit.report (Emit.run (Emit.entry (Emit.Feed.rowPins u) (Emit.Feed.rowPins v)))).ok)
    (CodeGen.joinPrice b u.1 v.1 u.2.1 v.2.1) (jointFee b u.1 v.1 u.2.1 v.2.1)
    (joinTest_gates u.2.2 v.2.2) (joint_eq b u.1 v.1 u.2.1 v.2.1 x y)
  unfold Emit.Feed.rowPins at h
  rw [joinInput_eq u.2.2 v.2.2 (join_room u.2.2 v.2.1)]
  simp only [fromPair,joinOn,loadChild_eq,front_concat,back_concat,Emit.Feed.rowPins,h,
    binaryWork,joinVisits,jointWidth,extraWork,addTraffic,joinTest]
  <;> rfl

def packedRun (w : Head) (xs ys f g : List Bool) :=
  let z := Emit.Feed.inspect w (Emit.Feed.marked u xs f) (Emit.Feed.marked v ys g)
  (extraWork z.work (fromPair u v z.reply.ok),z)

theorem packedRun_spec (w : Head) (hw : w.live.length = b) (xs ys f g : List Bool) :
    let r := packedRun u v w xs ys f g
    r.1 = extraWork (binaryWork u.2.2 v.2.2 + r.2.work) (joinInput u.2.2 v.2.2) ∧
      r.2.work ≤ Emit.Feed.budget u v ∧ r.2.width = w ∧
      r.2.left = Emit.Feed.marked u xs f ∧ r.2.right = Emit.Feed.marked v ys g := by
  obtain ⟨_,_,_,same,le⟩ := Emit.Feed.inspect_spec u v w hw xs ys f g
  refine ⟨?_,le,Emit.Feed.inspect_exact u v w hw xs ys f g⟩
  simp only [packedRun,same,(Emit.Feed.child_reply u v).1,fromPair_eq,extraWork,Nat.add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.fromPair_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.packedRun_spec
