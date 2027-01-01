import MathProofs.DyadicRank.StoredOffsetWord

/-! A collision producer has three constructors. Only the leaf is
given a naming function. Adjacent shifts are composed when entering
a child, before the child emits its first instruction. -/
noncomputable section
namespace DyadicRank.StoredOffset
open StoredJet (Program Site)
open StoredBuild.Block (shift move)
open StoredSink (Driver State drain drain_append send)
open StoredSink.Links (plus_size minus_size)
open Tape.Formula (File slot)
open Tape (Code)
variable {n p u v s k t : ℕ} {I J : Type} {P Q : Program n p}

inductive Tree : Program n p → Type
  | leaf {P : Program n p} (v : Driver P.code) : Tree P
  | plus {P Q : Program n p} (l : Tree P) (r : Tree Q) : Tree (StoredPad.plus P Q)
  | minus {P : Program n p} (l : Tree P) : Tree (StoredPad.minus P)

def Tree.run (A : ℕ) : {P : Program n p} → Tree P → Frame k P.k → State t → State t
  | _, .leaf v, a, x => v.run A (route a) x
  | _, @Tree.plus _ _ P Q l r, a, x =>
    let b := push a (by decide : 0 ≤ 1) (plus_size P Q le_rfl).1
    let y := l.run A b.1 x
    let c := push a (by decide : 1 ≤ 1) (plus_size P Q le_rfl).2.1
    let z := r.run A c.1 y
    let i := route a (slot (Site n p) (P.k+Q.k+1) 0)
    let j := route a (slot (Site n p) (P.k+Q.k+1) 1)
    send A i (.add i j) z
  | _, @Tree.minus _ _ P l, a, x =>
    let b := push a (by decide : 0 ≤ 1) (minus_size P le_rfl).1
    let y := l.run A b.1 x
    let i := route a (slot (Site n p) (P.k+1) 0)
    let j := route a (slot (Site n p) (P.k+1) 1)
    send A i (.mul i j) (send A j (.const (-1)) y)

theorem child (a : Frame k u) (hs : s ≤ 1) (hu : s+v ≤ u) (ps : Code (File I v)) :
    move (route (push a hs hu).1) ps = move (route a) (move (shift u s) ps) := by
  rw [Driver.move_comp,compose]

theorem split (f : I → J) (ps qs : Code I) :
    move f (ps ++ qs) = move f ps ++ move f qs := by simp only [move,List.map_append]

theorem Tree.sound (v : Tree P) (A : ℕ) (a : Frame k P.k) (x : State t) :
    v.run A a x = drain A (move (route a) P.code) x := by
  induction v generalizing x with
  | leaf v => exact v.sound A _ x
  | @plus P Q l r hl hr =>
    simp only [run,hl,hr,StoredPad.plus,split,drain_append]
    erw [child a (by decide : 0 ≤ 1) (plus_size P Q le_rfl).1 P.code,
      child a (by decide : 1 ≤ 1) (plus_size P Q le_rfl).2.1 Q.code]
    rfl
  | @minus P l hl =>
    simp only [run,hl,StoredPad.minus,split,drain_append]
    erw [child a (by decide : 0 ≤ 1) (minus_size P le_rfl).1 P.code]
    rfl

end DyadicRank.StoredOffset
