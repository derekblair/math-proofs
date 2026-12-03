module

public import K4D9P.QTree

/-! K4D9P.QDefs — edge list of a 21-bit Q-mask (bridge B4; Δ = 9 port of K4D10G.QDefs for phase B1; native, Neon review pending). Core Lean only. -/

@[expose] public section
namespace K4D9P
open K4D9C

def pr (p : Nat) : Nat × Nat := prs.getD p (0, 0)

def cqOf (qm : Nat) : List (Nat × Nat) := (List.range 21).filterMap fun p => if mem qm p then some (pr p) else none

end K4D9P
end
