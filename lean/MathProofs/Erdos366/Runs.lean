import MathProofs.Erdos366.Limit

/-!
## Notation for the finite box checks

The short form checks one box. In the long rows we combine consecutive
full-width blocks by a balanced tree of cuts. The expansion contains
only applications of the proved rules and closed kernel reductions.
-/
namespace Erdos366.Boxes

macro "box% " a:num b:num c:num u:num v:num w:num da:num db:num dc:num : term =>
  `(verify $a $b $c $u $v $w $da $db $dc (by decide +kernel))

open Lean in
macro "cubeRuns% " a:num b:num c:num count:num : term => do
  let v := quote (b.getNat + 1)
  let w := quote (c.getNat + 1)
  let rec runs : Nat → Nat → Nat → MacroM (TSyntax `term)
    | 0, _, _ => Macro.throwError "positive block count required"
    | depth + 1, i, k => do
      if k == 1 then
        `(verify $(quote i) $b $c $(quote (i + 16384)) $v $w 16384 1 1 (by decide +kernel))
      else
        let half := k / 2
        let l ← runs depth i half
        let r ← runs depth (i + 16384 * half) (k - half)
        `(cutA $l $r)
  runs count.getNat a.getNat count.getNat

end Erdos366.Boxes
