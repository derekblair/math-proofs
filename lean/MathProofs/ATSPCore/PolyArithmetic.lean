import MathProofs.ATSPCore.Polynomial

namespace ATSPCore.Meter.Poly
open Circuit
variable {X : Type} {s n a b k m l t u p q : X → ℕ}

lemma adder (h : Poly s n) (a : Poly s t) (d : Poly s u) :
    Poly s (fun x => addCost (n x) (t x) (u x)) := by
  unfold addCost
  repeat' first | assumption | apply c | apply add | apply mul

lemma minus (h : Poly s n) (a : Poly s t) (d : Poly s u) :
    Poly s (fun x => Chip.subCost (n x) (t x) (u x)) :=
  adder h (adder h a (d.add (c 1))) (c 1)

lemma scalar (h : Poly s b) : Poly s (fun x => unitCost (b x)) := by
  unfold unitCost scalarTicks scalarGates minCost sumCost lessCost
  repeat' first | assumption | apply c | apply adder | apply join | apply add | apply mul

lemma choose (h : Poly s n) (a : Poly s t) (d : Poly s u) :
    Poly s (fun x => electionCost (n x) (t x) (u x)) := by
  unfold electionCost
  repeat' first | assumption | apply c | apply add | apply mul

end ATSPCore.Meter.Poly
