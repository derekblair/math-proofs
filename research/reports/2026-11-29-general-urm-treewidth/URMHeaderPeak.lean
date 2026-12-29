import URMHeaderWord

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Sequential.Serial.Ribbon
open Returns (Head)
open Sequential.Serial.Ribbon.Spindle (turn_eq)
open Sequential.Serial.Ribbon.Spindle.ForkStep (turn_max)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (exit turn_path turn_room)
open KeyBits (tag tag_length)

def peak (q : ℕ) (s f h u : List Bool) :=
  let v := Nat.log 2 q+1
  Spindle.cells ⟨tag q s,f⟩ + max (max h.length (q/2+1)) v + max u.length v

def turning (r : File) (i : ℕ) :=
  Spindle.cells r.input + Source.turnSpace r.saved r.spare i

theorem turn_peak (v : File) :
    let cap := Spindle.cells v.input + Spindle.cells v.saved +
      max (Spindle.cells v.spare) (v.spare.live.length+v.saved.live.length)
    (∀ i, turning v i ≤ cap) ∧ turning v (2*v.saved.live.length+1) = cap := by
  constructor
  · intro i
    have h := (turn_room v.saved v.spare i).2.2.2
    unfold turning Source.turnSpace
    omega
  · have eq := (turn_path v.saved v.spare).end_eq
    have h := (turn_eq v.saved v.spare).2.2.2.1
    have z : Spindle.cells Spindle.ForkStep.Turn.idle = 0 := rfl
    unfold turning Source.turnSpace
    rw [eq]
    simp only [Sequential.Serial.Ribbon.Spindle.ForkStep.size,exit,z,h,turn_max,zero_add,add_zero]
    omega

/-- Count live and stale cells at every reachable point of the
quotient controller and after any number of turn transitions.
The last turn transition attains the common bound. -/
def Checked (q : ℕ) (s f h u : List Bool) : Prop :=
  let x : Head := ⟨tag q s,f⟩
  let r := collect x h u
  let start : Point := .load false ⟨x,⟨[],h⟩,⟨[],u⟩,0⟩
  Path start (.done r) ∧
    (∀ w, Path start w → w.file.paid ≤ bill q ∧ Header.size w.file ≤ peak q s f h u) ∧
    (∀ i, turning r i ≤ peak q s f h u) ∧
    turning r (2*(Nat.log 2 q+1)+1) = peak q s f h u

theorem checked (q : ℕ) (s f h u : List Bool) : Checked q s f h u := by
  let x : Head := ⟨tag q s,f⟩
  let r := collect x h u
  obtain ⟨_,empty,bits,_,a,b,c⟩ := collect_eq q s f h u
  have len : r.saved.live.length = Nat.log 2 q+1 := by
    simp only [r,x,bits,Setup.word,List.length_reverse,List.length_ofFn]
  have cap : Spindle.cells r.input + Spindle.cells r.saved +
      max (Spindle.cells r.spare) (r.spare.live.length+r.saved.live.length) = peak q s f h u := by
    rw [len]
    simp only [r,x,a,b,c,empty,List.length_nil,zero_add,peak]
    omega
  obtain ⟨le,eq⟩ := turn_peak r
  rw [len] at eq
  refine ⟨roll_path q s x ⟨[],h⟩ ⟨[],u⟩ 0 false rfl,?_,fun i => (le i).trans cap.le,?_⟩
  · intro w path
    have p := prefix_le q s x ⟨[],h⟩ ⟨[],u⟩ 0 rfl path
    refine ⟨p.1.trans (zero_add _).le,p.2.trans ?_⟩
    change Header.size r ≤ _
    unfold Header.size
    omega
  · exact eq.trans (by rw [← cap,len])

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.turn_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.checked
