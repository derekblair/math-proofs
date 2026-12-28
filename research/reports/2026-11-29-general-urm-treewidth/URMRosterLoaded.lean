import URMRosterLoadFee
import URMRosterPacked

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits Emit.Feed
open Stream.Returns (Head)

variable {b : ℕ} (u v : State b)
variable (a d : Head) (ha : a.live.length = b) (hd : d.live.length = depth b)
    (xs ys f g : List Bool)

/-- The only payload supplied to the fixed ports is the word
returned by the reader. Keep the actual transfer charge. -/
def loadAdd :=
  let t := loadRow a d (marked u xs f)
  extraWork t.work (insertOn u.2.2 (Emit.Feed.ports (rowWidth b u.1 u.2.1) t.word))

include ha hd in
theorem loadAdd_eq (good : Good u) :
    let t := loadRow a d (marked u xs f)
    loadAdd u a d xs f = extraWork (unaryWork u.2.2+t.work) (insertInput u.2.2) ∧
      t.restored = marked u xs f ∧ t.work ≤ loadFee b u.1 u.2.1 := by
  obtain ⟨bits,back,cost⟩ := loadRow_eq u good a d ha hd xs f
  refine ⟨?_,back,cost⟩
  have eq := insertRun_eq u.2.2
  unfold insertRun at eq
  simp only [loadAdd,bits,Emit.Feed.ports_eq,eq,extraWork,Nat.add_assoc]

/-- Reuse the two heads returned by compatibility inspection,
including their arbitrary unread tails and previously spent cells. -/
def loadJoin :=
  let z := Emit.Feed.inspect a (marked u xs f) (marked v ys g)
  let l := loadRow z.width d z.left
  let r := loadRow z.width d z.right
  let t := joinOn u v z.reply.ok (Emit.Feed.ports (rowWidth b u.1 u.2.1) l.word)
    (Emit.Feed.ports (rowWidth b v.1 v.2.1) r.word)
  extraWork (l.work+r.work+z.work) t

include ha hd in
theorem loadJoin_eq (hu : Good u) (hv : Good v) :
    let z := Emit.Feed.inspect a (marked u xs f) (marked v ys g)
    let l := loadRow z.width d z.left
    let r := loadRow z.width d z.right
    loadJoin u v a d xs ys f g =
      extraWork (binaryWork u.2.2 v.2.2+(l.work+r.work+z.work)) (joinInput u.2.2 v.2.2) ∧
      l.restored = marked u xs f ∧ r.restored = marked v ys g ∧
      l.work ≤ loadFee b u.1 u.2.1 ∧ r.work ≤ loadFee b v.1 v.2.1 ∧ z.work ≤ budget u v := by
  obtain ⟨width,left,right⟩ := inspect_exact u v a ha xs ys f g
  obtain ⟨_,_,_,reply,fee⟩ := inspect_spec u v a ha xs ys f g
  obtain ⟨x,p,k⟩ := loadRow_eq u hu a d ha hd xs f
  obtain ⟨y,q,h⟩ := loadRow_eq v hv a d ha hd ys g
  simp only [width,left,right]
  refine ⟨?_,p,q,k,h,fee⟩
  have eq := fromPair_eq u v
  simp only [fromPair] at eq
  simp only [loadJoin,width,left,right,x,y,Emit.Feed.ports_eq,reply,(child_reply u v).1,
    eq,extraWork,Nat.add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.loadAdd_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.loadJoin_eq
