import Std.Tactic
namespace RareShaft
def hues : List Nat := [1,2,3]
def values : List Nat := [0,1,2,3]
def palettes : List (List Nat) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1]]
theorem twoChoicesNonzero :
    values.all (fun w => hues.all (fun c => w != 0 || Nat.xor w c != 0))
       = true := by decide
theorem paletteTransitive :
   hues.all (fun a => hues.all (fun b => palettes.any
      (fun p => p[a]?.getD 0 == b))) = true := by decide
theorem paletteAdditive :
   palettes.all (fun p => values.all (fun a => values.all (fun b =>
     p[Nat.xor a b]?.getD 0 == Nat.xor (p[a]?.getD 0) (p[b]?.getD 0)))) = true := by decide
#print axioms twoChoicesNonzero
#print axioms paletteTransitive
#print axioms paletteAdditive
end RareShaft
