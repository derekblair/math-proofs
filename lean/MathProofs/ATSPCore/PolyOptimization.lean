import MathProofs.ATSPCore.PolyMatching
import MathProofs.ATSPCore.Optimization

namespace ATSPCore.Meter.Poly
open Circuit
variable {X : Type} {s n a b k m l t u p q : X → ℕ}

lemma roads (h : Poly s n) (g : Poly s b) (r : Poly s k) :
    Poly s (fun x => routeCap (n x) (b x) (k x)) := by
  unfold routeCap pathFactor pathFrame frameBits splitFee maskFee buildCost tableCap cellCount
    readCost comparison pathWidth
  with_reducible repeat' first | assumption | apply c | apply scalar | apply add | apply mul

lemma output (h : Poly s n) (g : Poly s b) :
    Poly s (fun x => outWidth (n x) (b x)) :=
  ((width h g).join (h.add g)).add (c 1)

lemma pins (h : Poly s n) (i : Poly s a) (g : Poly s b) (j : Poly s l) (r : Poly s k) :
    Poly s (fun x => pinCap (n x) (a x) (b x) (l x) (k x)) := by
  unfold pinCap guardCap bothCap
  with_reducible repeat' first
      | assumption | apply c | apply output | apply guards | apply assignment
      | apply roads | apply scalar | apply add | apply mul

lemma prices (h : Poly s n) (i : Poly s a) (g : Poly s b) (j : Poly s l) (r : Poly s k) :
    Poly s (fun x => priceCap (n x) (a x) (b x) (l x) (k x)) := by
  unfold priceCap allCap linkStreamCap pinStreamCap
  with_reducible repeat' first
      | assumption | apply output | apply memory | apply sequence | apply pins
      | apply scalar | apply add | apply mul

lemma layers (h : Poly s n) (i : Poly s a) (g : Poly s b) (j : Poly s l) (r : Poly s k) :
    Poly s (fun x => layerCap (n x) (a x) (b x) (l x) (k x)) := by
  simp only [layerCap,visitCap,pickFee,splitFee,maskFee]
  with_reducible repeat' first
      | assumption | apply c | apply output | apply memory | apply prices
      | apply scalar | apply add | apply mul

theorem optimum (h : Poly s n) (i : Poly s a) (g : Poly s b) (j : Poly s l) (r : Poly s k) :
    Poly s (fun x => workCap (n x) (a x) (b x) (l x) (k x)) := by
  unfold workCap rangeCap scanCost
  with_reducible repeat' first
      | assumption | apply c | apply output | apply memory | apply layers
      | apply scalar | apply add | apply mul

end ATSPCore.Meter.Poly
