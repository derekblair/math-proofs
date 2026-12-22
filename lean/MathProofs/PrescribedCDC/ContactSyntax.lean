import MathProofs.PrescribedCDC.Packing

/-!
# Input language for a certificate of terminal contact

The formula is a monotone expression in point membership, cheap cuts
and the two extreme sizes. Both elaborators produce literal data only.
The packed columns must separately agree with the original register.
A malformed choice of formula can make a test fail, but no mathematical
claim depends on how the formula was found.
-/

namespace MarkedTreeCut.FivePalette.Register.Packed

inductive Formula where
  | atom (x : ℕ)
  | conj (l r : Formula)
  | disj (l r : Formula)

def bits (x : ℕ) : Nibble := fun i => if x.testBit i.val then 1 else 0
def fromIndex (x : ℕ) := coords (bits (x / 16)) (bits x)
def fromMask (x : ℕ) := asMask (((x - 256) / 4) % 30 + 1)

open Lean Elab Term
elab "contact_formula% " t:term : term => do
  let .lit (.strVal text) := (← elabTermEnsuringType t (mkConst ``String)).consumeMData
    | throwError "Expected a string"
  let mut stack : List Expr := []
  for atom in (text.replace "\n" " ").trimAscii.toString.splitOn " " do
    if let some i := atom.toNat? then
      stack := mkApp (mkConst ``Formula.atom) (mkRawNatLit i) :: stack
    else
      let r :: l :: rest := stack | throwError "Unexpected operator"
      unless atom == "&" || atom == "|" do throwError "Unknown operator"
      let gate := if atom == "&" then ``Formula.conj else ``Formula.disj
      stack := mkApp2 (mkConst gate) l r :: rest
  let [result] := stack | throwError "Expected a single formula"
  return result

elab "contact_columns%" : term => do
  let mut source := (← getConstInfo ``data).value!
  let mut blocks : Array Nat := #[]
  while source.isAppOfArity ``List.cons 3 do
    let .lit (.natVal w) := source.appFn!.appArg! | throwError "Expected a numeric field"
    blocks := blocks.push w
    source := source.appArg!
  unless source.isAppOf ``List.nil do throwError "Expected the end of the block list"
  let ns := blocks.toList
  let vals := (List.range 352).map fun i => mkRawNatLit (collect i ns)
  Lean.Meta.mkListLit (mkConst ``Nat) vals
end MarkedTreeCut.FivePalette.Register.Packed
