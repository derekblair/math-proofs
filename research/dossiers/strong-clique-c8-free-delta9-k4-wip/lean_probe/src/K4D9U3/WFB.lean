module

public import K4D9U3.Check

/-! K4D9U3.WFB — the static well-formedness test `wfB q cq F` (core Lean, so certificate modules can check it without
Mathlib; soundness `wf_static` in K4D9U3.WF; erratum L-M1; K4D9U3 copy by nu3/mknu.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9U3
open K4D9C3

def wfB (q : Nat) (cq F : List (Nat × Nat)) : Bool :=
  cq.all (fun p => decide (p.1 < q) && decide (p.2 < q) && p.1 != p.2) &&
    (List.range 3).all (fun v => dF F v == ((List.range 3).filter fun w => w != v && isF F v w).length)

end K4D9U3
end
