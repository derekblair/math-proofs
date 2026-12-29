import MathProofs.DyadicRank.StoredHeadRectangle
import MathProofs.DyadicRank.StoredWordPanelNet

/-! Specialize both directions from a dirty slice. Neither the
branch choice nor the inherited count requires a rank oracle. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open StoredJet (Site)
open StoredBuild (Carry Lists)
open StoredNet (plus)
open StoredStream (clean lower across)
open Sieve.Pinned (middleInputs)
open Route (Input Tables route)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p q D : ℕ} [Fact q.Prime] {N : Input n} {d : Bank}

def compile (D A b q : ℕ) [Fact q.Prime] (d : Bank) (B : Lists n) :
    (h : ℕ) → List (Fin n) → Tables n h → ℕ → Carry n (Site n p) →
      StoredNet.Net (Site n p) Unit × ℕ
  | 0, _, _, _, _ => (StoredNet.scalar (.lit 0),0)
  | h+1, vs, T, k, C =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := factors (Site n p) A b q d T.lr s
    let c := factors (Site n p) A b q d T.rl t
    let x := rectangle D b q s t (fun i => across B T.lr T.rl C a (middleInputs n p i)) k a.length
    let y := rectangle D b q t s (fun i => across B T.rl T.lr C c (middleInputs n p i)) k c.length
    let l := compile D A b q d B h (left vs) T.ll x.2.1 (lower B T.rl C a)
    let r := compile D A b q d B h (right vs) T.rr y.2.1 (lower B T.lr C c)
    (plus (plus (plus l.1 r.1) x.1) y.1,l.2+r.2+x.2.2+y.2.2)

def controls (f : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => controls f h + controls f h + f + f

set_option maxHeartbeats 2400000 in
theorem compile_eq (hd : capacity N ≤ d.size) (b : ℕ) (B : Lists n)
    (h : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) (hk : k+(h+1)*n+1 ≤ D) :
    let T := (route (clean N) h vs).1
    compile D (bits (capacity N)) b q d B h vs T k C =
      (StoredStream.compile q b B h vs T k C,controls (decisionFee (precision n p D) p) h) := by
  induction h generalizing vs k C with
  | zero => rfl
  | succ h ih =>
    let T := (route (clean N) (h+1) vs).1
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    have hl := count_le (Site n p) (bits (capacity N)) b q d T.lr s
    have hr := count_le (Site n p) (bits (capacity N)) b q d T.rl t
    obtain ⟨u,v,x,y⟩ := StoredCut.widths hl hr hk
    dsimp only
    rw [compile,StoredStream.compile,controls]
    dsimp only
    rw [rectangle_eq b q s t _ x,rectangle_eq b q t s _ y]
    dsimp only [T,route] at u v ⊢
    rw [ih _ _ _ u,ih _ _ _ v]
    simp only [factors_eq (q := q) (Site n p) hd b]

end DyadicRank.StoredHead
