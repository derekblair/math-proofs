import MathProofs.ATSPCore.PolyArithmetic
import MathProofs.ATSPCore.Prescribe

namespace ATSPCore.Meter.Poly
open Circuit
variable {X : Type} {s n a b k m l t u p q : X → ℕ}

lemma width (h : Poly s n) (g : Poly s b) :
    Poly s (fun x => money (n x) (b x)) := by
  unfold money Chip.width
  with_reducible repeat' first | assumption | apply c | apply add | apply mul

lemma edge (h : Poly s a) (g : Poly s b) :
    Poly s (fun x => Chip.entryFee (a x) (b x)) := by
  unfold Chip.entryFee Chip.lowerFee Chip.offerFee
  with_reducible repeat' first
      | assumption | apply c | apply choose | apply minus | apply adder
      | apply add | apply mul

lemma adjust (h : Poly s n) (g : Poly s b) :
    Poly s (fun x => Chip.stepCost (n x) (b x)) := by
  unfold Chip.stepCost Chip.ownerCost Chip.pivotCost Chip.updateCost Chip.cmpCost Chip.slackCost
  with_reducible repeat' first
      | assumption | apply c | apply choose | apply minus | apply adder
      | apply add | apply mul

lemma table (h : Poly s n) (g : Poly s b) :
    Poly s (fun x => Chip.fees (n x) (b x)) := by
  unfold Chip.fees Chip.stateCost Chip.blockCost Chip.slots Chip.sumFee Chip.gatherFee
  with_reducible repeat' first | assumption | apply c | apply adjust | apply adder | apply add | apply mul

lemma matching (h : Poly s n) (i : Poly s a) (g : Poly s b) :
    Poly s (fun x => Chip.matchFee (n x) (a x) (b x)) := by
  have f := width h g
  unfold money at f
  unfold Chip.matchFee Chip.matchGates Chip.setup
  with_reducible repeat' first | assumption | apply c | apply table | apply edge | apply add | apply mul

lemma guards (h : Poly s n) (i : Poly s a) :
    Poly s (fun x => Guard.guardFee (n x) (a x)) := by
  unfold Guard.guardFee Guard.linkFee Guard.treeFee Guard.paidFee Guard.forcedFee Guard.pinFee
    Guard.joinFee Guard.sightFee Guard.seedFee floodFee floodStep
  with_reducible repeat' first | assumption | apply c | apply add | apply mul

lemma memory (h : Poly s n) (i : Poly s a) (j : Poly s l) :
    Poly s (fun x => ledger (n x) (a x) (l x)) := by
  unfold ledger rowDepth rowAlphabet
  with_reducible repeat' first | assumption | apply c | apply power | apply add | apply mul

lemma sequence (h : Poly s m) (g : Poly s b) (d : Poly s t) (e : Poly s k) (f : Poly s p) :
    Poly s (fun x => seqCap (m x) (b x) (t x) (k x) (p x)) := by
  unfold seqCap seqFee scanCost
  with_reducible repeat' first | assumption | apply c | apply scalar | apply add | apply mul

lemma assignment (h : Poly s n) (i : Poly s a) (g : Poly s b) (j : Poly s l) :
    Poly s (fun x => assignCap (n x) (a x) (b x) (l x)) := by
  unfold assignCap trialCap guardCap rowDepth rowAlphabet
  with_reducible repeat' first
      | assumption | apply c | apply sequence | apply memory | apply width
      | apply guards | apply matching | apply add | apply mul

end ATSPCore.Meter.Poly
