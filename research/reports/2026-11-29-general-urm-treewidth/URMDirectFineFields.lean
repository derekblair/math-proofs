import URMDirectFine

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
open KeyBits (tag)
open Sequential.Serial.Memory.Frame (marks_succ marks_push)
variable {α : Type} (f : Ports α)

def afterTag (xs s c : List Bool) (z : α) : Field → State α
  | .single d => .down xs (true::true::true::d::s) c (f.enterOne z)
  | .first => .scan .second xs s c z
  | .second => .word true xs (false::s) c [] z

def extraTag : Field → ℕ
  | .single _ => 8
  | .first => 0
  | .second => 2

theorem scan_path (h : Field) (i : ℕ) (xs s c : List Bool) (z : α) :
    Path f (.scan h (tag i xs) s c z) (7*(i+1)+extraTag h)
      (afterTag f xs (cells (tag i []).reverse s) c z h) := by
  induction i generalizing s with
  | zero => cases h <;> exact single f _
  | succ i ih =>
    rw [tag,tag,List.reverse_cons,cells_append,
      show 7*(i.succ+1)+extraTag h = 7+(7*(i+1)+extraTag h) by omega]
    exact Path.cons (u := .scan h (tag i xs) (true::true::s) c z) rfl (ih _)

def afterWord (xs s c : List Bool) (z : α) : Bool → State α
  | true => .word false xs s c [] z
  | false => .down xs (true::true::false::s) c (f.enterOne z)

def extraWord (a : Bool) := if a then 1 else 7

theorem word_path (a : Bool) (bits xs s d : List Bool) (z : α) :
    Path f (.word a (bits ++ xs) s (Sequential.Serial.Memory.Frame.marks bits.length) d z) (12*bits.length+extraWord a)
      (afterWord f xs (cells bits.reverse s) (Sequential.Serial.Memory.Frame.marks bits.length ++ d) z a) := by
  induction bits generalizing s d with
  | nil => cases a <;> exact single f _
  | cons x bits ih =>
    rw [List.cons_append,List.length_cons,marks_succ,List.reverse_cons,cells_append,
      List.cons_append,← marks_push,
      show 12*(bits.length+1)+extraWord a = 12+(12*bits.length+extraWord a) by omega]
    exact Path.cons (u := .word a (bits ++ xs) (true::x::s) (Sequential.Serial.Memory.Frame.marks bits.length)
      (true::d) z) (by cases a <;> rfl) (ih _ _)

theorem pop_path (h : Need) (bits xs s c d : List Bool) (z : α) :
    Path f (.pop h xs (cells bits (false::s)) c d z) (7*bits.length+3)
      (issue f xs s c (bits.reverse ++ d) z h) := by
  induction bits generalizing d with
  | nil => exact single f _
  | cons x bits ih =>
    rw [cells,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 7*(bits.length+1)+3 = 7+(7*bits.length+3) by omega]
    exact Path.cons (u := .pop h xs (cells bits (false::s)) c (x::d) z) rfl (ih _)

theorem restore_path (h : Need) (bits xs s c : List Bool) (z : α) :
    Path f (.pop h xs (saved bits s) c [] z) (7*bits.length+3) (issue f xs s c bits z h) := by
  have r := pop_path f h bits.reverse xs s c [] z
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at r
  exact r

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.scan_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.word_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.pop_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.restore_path
