import URMSpindleReplay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

open Forest.Stream.Returns (Head)

structure FileRead where
  data : List Bool
  original : List Bool
  timer : List Bool
  mask : List Bool
  work : ℕ

/-- Start each probe with a copy of the required mask as the
row tape. Its values are arbitrary. Its end stops the batch. -/
def loadBank (u b q : List Bool) : FileRead :=
  let a := duplicate q
  let v := Spindle.load ⟨u,[]⟩ ⟨b,[]⟩ [] [] [] [] []
  let z := Spindle.replay ⟨a.made,[]⟩ v ⟨[],[]⟩
  ⟨z.2.2.live,z.2.1.field.source.live,z.2.1.field.timer.live,a.kept,a.extra+z.2.1.work⟩

theorem loadBank_spec (d : ℕ) (b q : List Bool) :
    let z := loadBank (marks d) b q
    z.data = List.ofFn (draw (q.length*d) ⟨[],b⟩).1 ∧ z.original = b ∧
      z.timer = marks d ∧ z.mask = q ∧ z.work ≤ 32*(q.length*d)+24*q.length+6 := by
  have ok := Spindle.load_linked ⟨marks d,[]⟩ ⟨b,[]⟩ [] [] [] [] [] (d := d) rfl
  obtain ⟨_,_,active,out,cost,_⟩ := Spindle.replay_spec ⟨q,[]⟩ ok ⟨[],[]⟩
  have src := congrArg Cursor.src active.2.2.1
  change _ = List.ofFn (draw (q.length*d) ⟨[],b⟩).1 ++ [] at out
  rw [List.append_nil] at out
  unfold loadBank
  rw [duplicate_eq]
  refine ⟨out,src,active.2.1,rfl,?_⟩
  have le : forkFee q.length + (0+q.length*(32*d+6)+3) =
      32*(q.length*d)+24*q.length+6 := by unfold forkFee; ring
  exact (Nat.add_le_add_left cost (forkFee q.length)).trans le.le

theorem loadBank_cost (n m : ℕ) (b : List Bool) (q : Bus m) :
    let z := loadBank (marks (2+(n+1))) b (List.ofFn q)
    let h := bankSize n m
    z.work+5*h+(3*h+1) ≤ 64*(h+1) := by
  have fee := (loadBank_spec (2+(n+1)) b (List.ofFn q)).2.2.2.2
  rw [List.length_ofFn] at fee
  have h : m ≤ bankSize n m :=
    le_mul_of_one_le_right (Nat.zero_le _) (by omega : 1 ≤ 2+(n+1))
  unfold bankSize at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.loadBank_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.loadBank_cost
