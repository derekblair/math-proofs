module

public import K4D10G.QTree

/-! K4D10G.QDefs — edge list of a 21-bit Q-mask (bridge B4; native, Neon review pending). Core Lean only. -/

@[expose] public section
namespace K4D10G
open K4D10C

def pr (p : Nat) : Nat × Nat := prs.getD p (0, 0)

def cqOf (qm : Nat) : List (Nat × Nat) := (List.range 21).filterMap fun p => if mem qm p then some (pr p) else none

end K4D10G
end
