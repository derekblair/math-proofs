import URMExtentMetered

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open HeadTape (Cursor draw step restore)
open Memory.Frame (marks marks_succ)

structure Slice where
  head : Cursor
  timer : List Bool
  bits : List Bool
  reads : ℕ

/-- Each mark produces an ordered port bit, including padding, and
a fresh mark. Only actual input bits enter the return stack. The
counter records the number of slots and never controls a move. -/
def cut : List Bool → Cursor → List Bool → List Bool → ℕ → Slice
  | [], h, clock, held, p => ⟨h,clock,(restore held [] 0).1,p⟩
  | _::ds, h, clock, held, p =>
    cut ds (step h) (true::clock) (h.src.headD false::held) (p+1)

theorem cut_eq (d : ℕ) (h : Cursor) (i : ℕ) (s : List Bool) (p : ℕ) :
    cut (marks d) h (marks i) s p =
      ⟨(draw d h).2,marks (i+d),s.reverse ++ List.ofFn (draw d h).1,p+d⟩ := by
  induction d generalizing i h s p with
  | zero =>
    simp only [show marks 0 = [] by rfl, cut, HeadTape.restore_eq, draw, List.ofFn_zero,
      List.append_nil, add_zero]
  | succ d ih =>
    rw [marks_succ d,cut,← marks_succ i,ih]
    simp only [draw,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    rw [show i+1+d = i+d.succ by omega,show p+1+d = p+d.succ by omega]

def takeField (timer : List Bool) (h : Cursor) := cut timer h [] [] 0

theorem field_eq (d : ℕ) (h : Cursor) :
    takeField (marks d) h =
      ⟨(draw d h).2,marks d,List.ofFn (draw d h).1,d⟩ := by
  simpa only [zero_add,List.reverse_nil,List.nil_append] using cut_eq d h 0 [] 0

/-- Rewind to exhaustion, with no extent or fuel argument. -/
def home (h : Cursor) := (restore h.saved h.src 0).1

theorem home_eq (h : Cursor) : home h = HeadTape.contents h := by
  simp only [home,HeadTape.restore_eq,HeadTape.contents]

def clearTape : List Bool → List Bool
  | [] => []
  | _::xs => clearTape xs

theorem clear_eq (xs : List Bool) : clearTape xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.cut_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.field_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.home_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.clear_eq
