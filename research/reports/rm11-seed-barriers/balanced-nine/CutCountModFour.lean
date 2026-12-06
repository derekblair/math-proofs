import Lean
namespace CutCountModFour
def ones : List Bool → Int
  | [] => 0
  | b :: l => (if b then 1 else 0) + ones l
def pairs : List Bool → Int
  | [] => 0
  | b :: l => (if b then ones l else 0) + pairs l
theorem parity_expansion (l : List Bool) :
    (ones l - 2 * pairs l) % 4 = ones l % 2 := by
  induction l with
  | nil => decide
  | cons b l ih =>
    cases b <;> simp [ones, pairs] <;> omega
def triples : List Bool → Int
  | [] => 0
  | b :: l => (if b then pairs l else 0) + triples l
theorem parity_expansion_mod8 (l : List Bool) :
    (ones l - 2 * pairs l + 4 * triples l) % 8 = ones l % 2 := by
  induction l with
  | nil => decide
  | cons b l ih =>
    cases b <;> simp [ones, pairs, triples] <;> omega
end CutCountModFour
#print axioms CutCountModFour.parity_expansion_mod8
#print axioms CutCountModFour.parity_expansion
