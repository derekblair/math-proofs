import Std.Tactic.BVDecide

namespace AffineSupport

def even (w : BitVec 6) : Bool :=
  !(xor (xor (w.getLsbD 0) (w.getLsbD 1))
      (xor (xor (w.getLsbD 2) (w.getLsbD 3))
        (xor (w.getLsbD 4) (w.getLsbD 5))))

def onSide (w v b : BitVec 6) : BitVec 6 :=
  let x := w &&& (~~~v)
  if even x then x else x ^^^ b

theorem split (u v w b : BitVec 6)
    (cover : u ||| v = 63)
    (single : b &&& (b - 1) = 0)
    (nonzero : b ≠ 0)
    (bu : b &&& u = b) (bv : b &&& v = b)
    (par : even w = true) :
    let x := onSide w v b
    let y := w ^^^ x
    (x &&& (~~~u) = 0) ∧ (y &&& (~~~v) = 0) ∧
       (even x = true) ∧ (even y = true) := by
  unfold onSide even at *
  bv_decide

theorem pivot (u v : BitVec 6) (h : u &&& v ≠ 0) :
    let z := u &&& v
    let b := z &&& (-z)
    b ≠ 0 ∧ b &&& (b-1) = 0 ∧ b &&& u = b ∧ b &&& v = b := by
  bv_decide

end AffineSupport
