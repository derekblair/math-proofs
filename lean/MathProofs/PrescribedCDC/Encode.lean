import Lean

/-!
# Reading the certificate as natural-number literals

Only data is produced here. The logical reduction works for *any* such
list, so even a bug in this reader could not prove an invalid theorem.
Keeping text parsing out of the Boolean test permits kernel reduction.
-/

namespace MarkedTreeCut.FivePalette.Register

open Lean Elab Term

private def encode (line : String) : Option Nat := do
  let [a,b,c,d,t] := line.splitOn " " | none
  let mut bits := 0
  for text in [d,c,b,a] do
    let w ← text.toNat?
    guard (w < 2^64 && toString w == text)
    bits := bits * 2^64 + w
  let cs := t.toList
  guard (cs.length == 32)
  let mut cap := 0
  for c in cs.reverse do
    guard ('0' ≤ c && c ≤ '4')
    cap := cap * 8 + (c.toNat - '0'.toNat)
  return cap * 2^256 + bits

/-- One natural per block, with 352 low bits per row and a leading 1. -/
elab "encode_register% " t:term : term => do
  let expr ← elabTermEnsuringType t (mkConst ``String)
  let .lit (.strVal text) := expr.consumeMData | throwError "Expected a string literal"
  let seed :: lines := text.splitOn "\n" | throwError "Empty register"
  unless seed == "1 0 0 0 00000000000000001111111111111111" do throwError "Wrong seed"
  let mut blocks := []
  let mut block := 1
  let mut used := 0
  for line in lines.reverse do
    if line.isEmpty then continue
    let some x := encode line | throwError "Malformed row"
    block := (block <<< 352) + x
    used := used + 1
    if used == 256 then
      blocks := mkRawNatLit block :: blocks
      block := 1
      used := 0
  if used != 0 then blocks := mkRawNatLit block :: blocks
  Meta.mkListLit (mkConst ``Nat) blocks

end MarkedTreeCut.FivePalette.Register
