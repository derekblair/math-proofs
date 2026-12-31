import MathProofs.DyadicRank.StoredTransitCall

/-! Keep the parent's saved output below the right operand. Each
summand uses the same local source. Only calls add transport fees. -/
noncomputable section
namespace DyadicRank.StoredTransit
open StoredOffset (route push split child)
open StoredSink (drain_append send Driver)
open StoredSink.Links (plus_size minus_size)
open StoredJet (Program Site)
open Tape.Formula (slot)
variable {n p i j : ℕ} {P Q : Program n p} {f : ℕ → ℕ}

def empty (n p : ℕ) (f : ℕ → ℕ) : Pass (StoredPad.empty n p) f 0 where
  run A a s := ((Driver.empty n p).run A (route a) s,0)
  sound := by
    intro k t A a s
    rw [Driver.sound,Nat.zero_mul]

def plus (l : Pass P f i) (r : Pass Q f j) : Pass (StoredPad.plus P Q) f (i+j) where
  run A a s :=
    let x := l.run A (push a (by decide : 0 ≤ 1) (plus_size P Q le_rfl).1).1 s
    let y := r.run A (push a (by decide : 1 ≤ 1) (plus_size P Q le_rfl).2.1).1 x.1
    let u := route a (slot (Site n p) (P.k+Q.k+1) 0)
    let v := route a (slot (Site n p) (P.k+Q.k+1) 1)
    (send A u (.add u v) y.1,x.2+y.2)
  sound := by
    intro k t A a s
    simp only [l.sound,r.sound,StoredPad.plus,split,drain_append,Nat.add_mul]
    erw [child a (by decide : 0 ≤ 1) (plus_size P Q le_rfl).1 P.code,
      child a (by decide : 1 ≤ 1) (plus_size P Q le_rfl).2.1 Q.code]
    rfl

def minus (l : Pass P f i) : Pass (StoredPad.minus P) f i where
  run A a s :=
    let x := l.run A (push a (by decide : 0 ≤ 1) (minus_size P le_rfl).1).1 s
    let u := route a (slot (Site n p) (P.k+1) 0)
    let v := route a (slot (Site n p) (P.k+1) 1)
    (send A u (.mul u v) (send A v (.const (-1)) x.1),x.2)
  sound := by
    intro k t A a s
    simp only [l.sound,StoredPad.minus,split,drain_append]
    erw [child a (by decide : 0 ≤ 1) (minus_size P le_rfl).1 P.code]
    rfl

end DyadicRank.StoredTransit
