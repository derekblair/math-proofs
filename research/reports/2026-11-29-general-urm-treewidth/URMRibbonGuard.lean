import URMRibbonSizes

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks marks_succ)

/-- Cancel bank marks against input marks. Return a fresh bank
timer and the surplus input marks for the guard prefix. -/
def cancel : List Bool → List Bool → List Bool → ℕ → Memory.Frame.Pair
  | [], xs, done, p => ⟨xs,done,p+1⟩
  | _::bs, xs, done, p => cancel bs xs.tail (true::done) (p+7)

theorem cancel_eq (h g i p : ℕ) :
    cancel (marks h) (marks (g+h)) (marks i) p =
      ⟨marks g,marks (i+h),p+7*h+1⟩ := by
  induction h generalizing i p with
  | zero => rfl
  | succ h ih =>
    rw [marks_succ h,show g+h.succ = g+h+1 by omega,marks_succ (g+h),
      cancel,List.tail_cons,← marks_succ i,ih]
    rw [show i+1+h = i+h.succ by omega,show p+7+7*h+1 = p+7*h.succ+1 by omega]

structure Guard where
  bad : Bool
  bank : List Bool
  reads : ℕ

def checkGuard : List Bool → List Bool → Bool → ℕ → Guard
  | [], xs, bad, r => ⟨bad,xs,r⟩
  | _::ds, xs, bad, r =>
    checkGuard ds xs.tail (bad || xs.headD false) (r+1)

theorem guard_eq (g : ℕ) (xs : List Bool) (bad : Bool) (r : ℕ) :
    checkGuard (marks g) xs bad r =
      ⟨(HeadTape.screen g xs bad).1,(HeadTape.screen g xs bad).2,r+g⟩ := by
  induction g generalizing xs bad r with
  | zero => rfl
  | succ g ih =>
    rw [marks_succ g,checkGuard,ih,HeadTape.screen,show r+1+g = r+g.succ by omega]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.cancel_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.guard_eq
