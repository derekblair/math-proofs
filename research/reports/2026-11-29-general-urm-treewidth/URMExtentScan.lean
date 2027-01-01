import URMExtentLengths

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Memory.Frame

structure Scan where
  saved : List Bool
  count : List Bool
  pin : List Bool
  left : List Bool
  cost : ℕ

/-- Each step consumes exactly one program bit. At a boundary,
use two copies of the current pin length and two extra marks.
The current bit already accounts for the third extra position. -/
def scan : List Bool → List Bool → List Bool → List Bool → List Bool → ℕ → Scan
  | [], c, d, t, s, p => ⟨s,t,d,c,p+1⟩
  | x::xs, _::c, d, t, s, p => scan xs c d t (x::s) (p+8)
  | x::xs, [], d, t, s, p =>
    let z := tick (tick ⟨d,[],p⟩)
    scan xs (true::true::z.second) (true::z.first) (true::t) (x::s) (z.cost+14)

theorem segment (xs ys d t s : List Bool) (p : ℕ) :
    scan (xs ++ ys) (marks xs.length) d t s p =
      scan ys [] d t (xs.reverse ++ s) (p+8*xs.length) := by
  induction xs generalizing s p with
  | nil => simp [marks]
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,marks_succ,scan,ih,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show p+8+8*xs.length = p+8*(xs.length+1) by omega]

theorem boundary (x : Bool) (xs : List Bool) (d j : ℕ) (s : List Bool) (p : ℕ) :
    scan (x::xs) [] (marks d) (marks j) s p =
      scan xs (marks (2*d+2)) (marks (d+1)) (marks (j+1)) (x::s) (p+14*d+16) := by
  have a := tick_eq d 0 p
  rw [zero_add] at a
  change tick ⟨marks d,[],p⟩ = _ at a
  simp only [scan,a,tick_eq,← marks_succ]
  rw [show d+d+1+1 = 2*d+2 by omega,show p+7*d+1+7*d+1+14 = p+14*d+16 by omega]

theorem split_at {xs : List Bool} {n k : ℕ} (len : xs.length = n+k) :
    ∃ us vs : List Bool, xs = us ++ vs ∧ us.length = n ∧ vs.length = k := by
  refine ⟨xs.take n,xs.drop n,(List.take_append_drop n xs).symm,?_,?_⟩
  · rw [List.length_take,min_eq_left (show n ≤ xs.length by omega)]
  · rw [List.length_drop]; omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.segment
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.boundary
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.split_at
