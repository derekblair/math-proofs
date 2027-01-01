import URMSpanInterior

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Routing
open Memory.Frame (marks marks_succ)

/-- Count physical marks and both persistent packs. For the
program cursor and the parser clocks count their live bits only. -/
def boundary (u : Deck) :=
  u.files.space+u.program.saved.length+u.program.src.length+
    u.clocks.cell.length+u.clocks.edges.length+u.clocks.past.length+u.socket.length

def limit (n m r : ℕ) :=
  bound n m (bankSize n m) (r*cellBits n m)+tapeBits n m r+
    cellBits n m+m+r+(2+(n+1))+r

def cut (u : Kit) (t b : List Bool) (j : ℕ) :=
  (Decision.Sieve.sweep (u.steps.take j) [] (startDeck u t b) 0).1.2

def finalFiles (u : Kit) (t b : List Bool) :=
  (terminal (Decision.Sieve.sweep u.steps [] (startDeck u t b) 0).1.2).result

/-- Reserve the full mark head at every pause. Also
include independent pauses of all readers and selectors. The
answer has its own physical head at release. -/
def Solve (n m r : ℕ) (u : Kit) (t b : List Bool) : Prop :=
  (∀ j ≤ u.steps.length,
    let x := cut u t b j
    let a := boundary x+u.steps.length
    a ≤ limit n m r ∧ Span.Interior x a (limit n m r+Span.extra n m r)) ∧
    let z := finalFiles u t b
    z.files.space+cells z.out ≤ bound n m (bankSize n m) (r*cellBits n m)+cellBits n m

theorem take_marks (j r : ℕ) (h : j ≤ r) : (marks r).take j = marks j := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [marks_succ r,marks_succ j]
      exact congrArg (List.cons true) (ih r (by omega))

theorem cut_eq (n m j r : ℕ) (t b : List Bool) (h : j ≤ r) :
    cut (kit n m r) t b j = prefixDeck n m j t b := by
  simp only [cut,Decision.Sieve.sweep_eq,kit,take_marks j r h] <;> rfl

theorem solve {n m r : ℕ} {t b : List Bool}
    (tc : t.length = tapeBits n m r) (bc : b.length = bankSize n m) :
    Solve n m r (kit n m r) t b := by
  have len : (kit n m r).steps.length = r := Extent.marks_length r
  constructor
  · intro j h
    rw [len] at h
    rw [cut_eq n m j r t b h,len]
    suffices le : boundary (prefixDeck n m j t b)+r ≤ limit n m r from
      ⟨le,Span.interior tc bc h le⟩
    have cap := (prefix_limits n m j t b).space
    have ok := prefixDeck_fits n m j t b
    have word := congrArg List.length (HeadTape.execute_space n m j t b).1
    have reg := Nat.mul_le_mul_right (cellBits n m) h
    simp only [HeadTape.contents,List.length_append,List.length_reverse,tc] at word
    simp only [boundary,ok.code,ok.time,ok.socket,timers,Extent.marks_length,limit]
    simp only [bound,bc] at cap ⊢
    omega
  · have h := end_limits n m r t b
    rw [bc] at h
    simp only [finalFiles,Decision.Sieve.sweep_eq]
    exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.take_marks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.cut_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.solve
