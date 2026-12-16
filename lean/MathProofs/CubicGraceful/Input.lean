import MathProofs.CubicGraceful.Certificate

/-! Compact input for long lists of connected representatives. This
term elaborator only prepares data. Its output is a literal list of
entries passed to exactly the same kernel check as the short lists. -/
namespace CubicGraceful.Refine.Input

def pack (xs : List ℕ) := xs.foldr (fun x a => x + 32*a) 0

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, a => if a = 0 then [] else (a%32 - 1) :: unpack k (a/32)

/-- The lower part gives the code modulo m factorial. The quotient
stores pin instructions in five-bit fields with a unit offset. -/
def expand (n a : ℕ) : ℕ × ℕ × ℕ × ℕ × List ℕ := Id.run do
  let m := 3*n/2
  let code := a % m.factorial
  let ps := unpack (a.log2+1) (a / m.factorial)
  let mut edges : List (ℕ × ℕ) := []
  let mut z := code
  for i in [:m] do
    let x := z % (i+1)
    edges := (x, x+(m-i)) :: edges
    z := z / (i+1)
  let adjacent := fun x => edges.reverse.filterMap fun (u,v) =>
    if u = x then some v else if v = x then some u else none
  let mut labels := [0]
  for i in [:n] do
    for y in adjacent (labels[i]?.getD 0) do
      if !labels.contains y then labels := labels ++ [y]
  let table := pack (labels.flatMap fun x => (adjacent x).map fun y => labels.idxOf y)
  let pairs := pack (edges.flatMap fun (x,y) => [labels.idxOf x,labels.idxOf y])
  return (table,code,pack labels,pairs,ps)

/-- The fingerprint and weight are evaluated during the kernel check.
Only parsing the graph and its witness is left to the elaborator. -/
def complete (k d t code labels pairs : ℕ) (ps : List ℕ) : Entry :=
  let n := k+1
  ⟨t,code,labels,pairs,ps,key n t d,n.factorial / estimate t (colors n t d) ps⟩

open Lean Elab Term

def literal (n d a : ℕ) : MetaM Expr := do
  let (table,code,labels,pairs,program) := expand n a
  let ps ← Meta.mkListLit (mkConst ``Nat) (program.map mkRawNatLit)
  return mkApp7 (mkConst ``complete) (mkRawNatLit (n-1)) (mkRawNatLit d)
    (mkRawNatLit table) (mkRawNatLit code) (mkRawNatLit labels) (mkRawNatLit pairs) ps

elab "cubicRows% " n:num d:num "[" xs:num,* "]" : term => do
  let es ← xs.getElems.toList.mapM fun x => literal n.getNat d.getNat x.getNat
  Meta.mkListLit (mkConst ``Entry) es

end CubicGraceful.Refine.Input
