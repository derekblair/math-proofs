module

public import K4D9B.Step
public import K4D9B.BankD
public import K4D9B.Bank9D
public import Mathlib.Tactic.IntervalCases

/-! K4D9B.Step9.C — the SC-cut bank indices (split from Step9 by b3d9/stepsplit/splitstep.py). -/

@[expose] public section
namespace K4D9B.St

/-- the SC-cut (non-viable) bank9 indices -/
def cut9 : List Nat := [10, 26, 75, 143, 153, 158, 165, 171, 176, 299, 301, 307, 320]

end K4D9B.St
end
