import MathProofs.ATSPCore.PolyOptimization
import MathProofs.ATSPCore.Programs
import MathProofs.ATSPCore.FallbackBill

namespace ATSPCore.Meter.Poly
open Circuit
variable {X : Type} {s n a b k m l t u p q : X → ℕ}

lemma net (h : Poly s n) (i : Poly s a) (g : Poly s k) :
    Poly s (fun x => netSize (n x) (a x) (k x)) := by
  unfold netSize
  with_reducible repeat' first | assumption | apply c | apply add | apply mul

lemma arithmetic (g : Poly s b) : Poly s (fun x => arithmeticSize (b x)) := by
  have size : Poly s (fun x => unitSize (b x)) := by
    unfold unitSize scalarGates minCost sumCost lessCost
    with_reducible repeat' first
      | assumption | apply c | apply net | apply adder | apply join
      | apply add | apply mul
  exact size.add size

lemma program (h : Poly s n) (i : Poly s a) (g : Poly s b) :
    Poly s (fun x => programSize (n x) (a x) (b x)) := by
  have mg : Poly s (fun x => Chip.matchGates (n x) (a x) (b x)) :=
    (matching h i g).mono (fun _ => Nat.le_add_right ..)
  unfold programSize Chip.portCount guardPorts inputBits pathWidth
  with_reducible repeat' first
      | assumption | apply c | apply net | apply width | apply output
      | apply guards | apply arithmetic | apply add | apply mul

lemma log (h : Poly s n) : Poly s (fun x => Nat.clog 2 (n x)) :=
  h.mono fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

lemma backup (h : Poly s n) (g : Poly s b) : Poly s (fun x => fallCap (n x) (b x)) := by
  unfold fallCap scanCost closeCap bothCap
  with_reducible repeat' first
      | assumption | apply c | apply scalar | apply width | apply output
      | apply roads | apply log | apply add | apply mul

end ATSPCore.Meter.Poly
