import URMFrameReplay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
def marks (i : ℕ) := List.replicate i true

theorem marks_succ (i : ℕ) : marks (i+1) = true::marks i := by
  simp only [marks,List.replicate_succ]

theorem marks_push (i : ℕ) (l : List Bool) :
    marks i ++ true::l = true::(marks i ++ l) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [marks_succ,List.cons_append,List.cons_append,ih]

theorem rev_marks (i : ℕ) : (marks i).reverse = marks i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [marks_succ,List.reverse_cons,ih,marks_push i [],List.append_nil]

structure Tracks where
  cursor : List Bool
  writes : List Bool
  reads : List Bool
  blank : List Bool
  cost : ℕ

/-- Transfer each mark to three stacks. The new cursor starts
one mark ahead. The zero and both controls follow the address
on each track, with the last control on top. -/
def fan (x : Bool) : List Bool → Tracks → Tracks
  | [], s => ⟨s.cursor,x::true::false::s.writes,false::false::false::s.reads,
      false::s.blank,s.cost+22⟩
  | _::i, s => fan x i ⟨true::s.cursor,true::s.writes,true::s.reads,s.blank,s.cost+9⟩

theorem fan_eq (x : Bool) (i j : ℕ) (w r a : List Bool) (p : ℕ) :
    fan x (marks i) ⟨marks j,w,r,a,p⟩ =
      ⟨marks (j+i),x::true::false::(marks i ++ w),false::false::false::(marks i ++ r),
        false::a,p+9*i+22⟩ := by
  induction i generalizing j w r p with
  | zero => simp [marks,fan]
  | succ i ih =>
    rw [marks_succ,fan,← marks_succ j,ih,marks_push,marks_push]
    rw [List.cons_append,List.cons_append,show j+1+i = j+i.succ by omega,
      show p+9+9*i+22 = p+9*i.succ+22 by omega]

def drive : List Bool → Tracks → Tracks
  | [], s => { s with cost := s.cost+1 }
  | x::xs, s =>
    drive xs (fan x s.cursor ⟨[true],s.writes,s.reads,s.blank,s.cost⟩)

theorem rev_track (w : Bool) (i : ℕ) (x : Bool) (xs : List Bool) :
    (track w i (x::xs)).reverse =
      (track w (i+1) xs).reverse ++ ((w && x)::w::false::marks i) := by
  rw [track_step]
  change (marks i ++ _).reverse = _
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,rev_marks]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.marks_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.marks_push
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.rev_marks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.fan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.rev_track
