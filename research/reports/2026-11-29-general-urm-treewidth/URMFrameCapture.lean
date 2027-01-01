import URMFrameClock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open KeyBits

structure Buffer where
  rev : List Bool
  rest : List Bool
  cost : ℕ

/-- The header pass saves the delimiter too. For the second
tag alone it leaves a further stack of one mark per edge. -/
def header (save : Bool) : List Bool → List Bool → List Bool → ℕ → Buffer × List Bool
  | [], s, t, p => (⟨s,[],p⟩,t)
  | false::xs, s, t, p => (⟨false::s,xs,p+5⟩,t)
  | true::xs, s, t, p =>
    if save then header save xs (true::s) (true::t) (p+7)
    else header save xs (true::s) t (p+5)

theorem first_header (u : ℕ) (xs tail s : List Bool) (p : ℕ) :
    header false (tag u xs ++ tail) s [] p =
      (⟨(tag u []).reverse ++ s,xs ++ tail,p+5*(u+1)⟩,[]) := by
  induction u generalizing s p with
  | zero => rfl
  | succ u ih =>
    simp only [tag,List.cons_append,header,Bool.false_eq_true,if_false,ih,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show p+5+5*(u+1) = p+5*(u.succ+1) by omega]

theorem next_header (v j : ℕ) (xs tail s : List Bool) (p : ℕ) :
    header true (tag v xs ++ tail) s (marks j) p =
      (⟨(tag v []).reverse ++ s,xs ++ tail,p+7*v+5⟩,marks (j+v)) := by
  induction v generalizing j s p with
  | zero => simp [tag,header]
  | succ v ih =>
    simp only [tag,List.cons_append,header,if_true,if_pos (rfl : true = true),
      ← marks_succ,ih,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show j+1+v = j+v.succ by omega,show p+7+7*v+5 = p+7*v.succ+5 by omega]

/-- Each clock mark pays for one input pop and one buffer push.
The empty-clock test precedes any attempt to read the next bit. -/
def capture : List Bool → List Bool → List Bool → ℕ → Buffer
  | _::t, x::xs, s, p => capture t xs (x::s) (p+7)
  | _, xs, s, p => ⟨s,xs,p+1⟩

theorem capture_eq (xs tail s : List Bool) (p : ℕ) :
    capture (marks xs.length) (xs ++ tail) s p =
      ⟨xs.reverse ++ s,tail,p+7*xs.length+1⟩ := by
  induction xs generalizing s p with
  | nil => simp [marks,capture]
  | cons x xs ih =>
    simp only [List.length_cons,marks_succ,List.cons_append,capture,ih,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1 <;> omega

theorem rev_tag (i : ℕ) (xs : List Bool) :
    (tag i xs).reverse = xs.reverse ++ (tag i []).reverse := by
  induction i with
  | zero => simp [tag]
  | succ i ih => rw [tag,tag,List.reverse_cons,ih,List.reverse_cons,List.append_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.first_header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.next_header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.capture_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.rev_tag
