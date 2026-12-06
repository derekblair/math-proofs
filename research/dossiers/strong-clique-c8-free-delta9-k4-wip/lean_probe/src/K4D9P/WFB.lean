module

public import K4D9P.Check

/-! K4D9P.WFB — the static well-formedness test `wfB q cq F` (core Lean, so certificate modules can check it without
Mathlib; soundness `wf_static` in K4D9P.WF; erratum L-M1; native, Neon review pending). -/

@[expose] public section
namespace K4D9P
open K4D9C

def wfB (q : Nat) (cq F : List (Nat × Nat)) : Bool :=
  cq.all (fun p => decide (p.1 < q) && decide (p.2 < q) && p.1 != p.2) &&
    (List.range 4).all (fun v => dF F v == ((List.range 4).filter fun w => w != v && isF F v w).length)

end K4D9P
end
