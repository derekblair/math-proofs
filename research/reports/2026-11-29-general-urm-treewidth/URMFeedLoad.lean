import URMFeedCollect
import URMFeedClock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
open Stream.Returns (Head)
open Sequential.HeadTape (Cursor contents draw draw_spec)
open Sequential.Serial.Ribbon hiding inspect
open KeyBits
open Routing hiding route

/-- Consume two self-delimiting tags, synthesize the payload timer,
then take all fields and return the marked row to its original position. -/
def loadRow (a d s : Head) :=
  let h := header s
  let t := rowClock a d h.1.kept
  let r := collect t.1 h.1.source h.1.kept
  {r with work := h.2+t.2+r.work}

def loadFee (b n m : ℕ) := 86*rowWidth b n m+11*(3*b+m+3)+67

theorem row_span (b n m : ℕ) :
    let w := fieldWidth b n m
    rowWidth b n m = b*(2+w)+m*(1+3*w) := by
  simp only [rowWidth,spanBits_eq]
  ring

variable {b : ℕ} (u : State b)

theorem loadRow_eq (good : Good u) (a d : Head) (ha : a.live.length = b)
    (hd : d.live.length = depth b) (xs f : List Bool) :
    let s := marked u xs f
    let z := loadRow a d s
    z.word = payload ((rowField b u.1 u.2.1).bits u.2.2) ∧ z.restored = s ∧
      z.work ≤ loadFee b u.1 u.2.1 := by
  let p := headBits (u.1+1) u.2.1
  let x := (rowField b u.1 u.2.1).bits u.2.2
  let W := rowWidth b u.1 u.2.1
  have timerSpec := rowClock_eq a d ha hd u.1 u.2.1 []
  have len : b*(2+depth b)+u.2.1*(1+3*depth b) = W := by
    unfold W
    rw [row_span,CodeGen.field_eq good.2.1 good.2.2.1]
  rw [len] at timerSpec
  have count : p.length = u.1+u.2.1+3 := by
    simp only [p,headBits,List.length_append,tag_length,List.length_nil]
    omega
  have h := good.2.1
  obtain ⟨bits,back,work⟩ := collect_eq x p xs f
  obtain ⟨t,fee⟩ := timerSpec
  simp only [marked_eq,loadRow,header_eq,t]
  refine ⟨bits,back,?_⟩
  change 6*(u.1+1+u.2.1+2)+(rowClock a d ⟨p.reverse,[]⟩).2+
    (collect (timer W) ⟨List.ofFn x ++ xs,p.reverse ++ f⟩ ⟨p.reverse,[]⟩).work ≤ _
  simp only [loadFee,W,p] at work count fee ⊢
  omega

/-- A view of a delivered payload on the old fixed ports.
The change of representation is still a grouped operation. -/
def ports (w : ℕ) (x : Head) := (Sequential.pull w x.live).value

theorem ports_eq {w : ℕ} (x : Bus w) : ports w (payload x) = x := by
  have z := Sequential.pull_spec w x []
  rw [List.append_nil] at z
  simp only [ports,payload,z]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.row_span
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.loadRow_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.ports_eq
