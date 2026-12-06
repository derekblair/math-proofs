module

public import K4D9Z.Chk

/-! K4D9Z.Root — the 120 root patterns (ge, Pp, Pm) of the 9v base tree, verbatim from K4D10Z.Root (GATE0B Stage 1 uses
K4D10Z.Norm verbatim); survivors are module-local in K4D9Z (native, Neon review pending). -/

@[expose] public section
namespace K4D9Z

def cellOf (d0 k1 k2 i : Nat) : Nat :=
  if i = 0 then 0 else if i = 1 then 1 else if i ≤ 1 + k1 then 2 else if i ≤ d0 then 3 else if i ≤ d0 + k2 then 4 else 5
def geB (d0 k1 k2 i j : Nat) : Bool :=
  decide (i < 9) && decide (j < 9) && ((i == 0 && decide (1 ≤ j)) ||
    (decide (i < j) && cellOf d0 k1 k2 i == cellOf d0 k1 k2 j) || (i == 1 && decide (2 ≤ j) && decide (j ≤ d0)))
def inN1 (d0 k1 k2 b : Nat) : Bool := decide (b ≤ 1 + k1) || (decide (d0 < b) && decide (b ≤ d0 + k2))
def PpB (d0 k1 k2 a b : Nat) : Bool :=
  (a == 0 && decide (1 ≤ b) && decide (b ≤ d0) && decide (b < 9)) ||
  (a == 1 && decide (2 ≤ b) && decide (b < 9) && inN1 d0 k1 k2 b)
def PmB (d0 k1 k2 a b : Nat) : Bool :=
  (a == 0 && decide (d0 < b) && decide (b < 9)) || (a == 1 && decide (2 ≤ b) && decide (b < 9) && !inN1 d0 k1 k2 b)
def pairs9 : List (Nat × Nat) := (List.range 9).flatMap (fun a => (List.range 9).map (fun b => (a, b)))
def geOf (d0 k1 k2 : Nat) : List (Nat × Nat) := pairs9.filter (fun p => geB d0 k1 k2 p.1 p.2)
def PpOf (d0 k1 k2 : Nat) : List (Nat × Nat) := pairs9.filter (fun p => PpB d0 k1 k2 p.1 p.2)
def PmOf (d0 k1 k2 : Nat) : List (Nat × Nat) := pairs9.filter (fun p => PmB d0 k1 k2 p.1 p.2)

end K4D9Z
end
