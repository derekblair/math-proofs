import MathProofs.DyadicRank.StoredHeadFactors
import MathProofs.DyadicRank.StoredWordPanelNet

/-! Specialize both cut directions from a scratch bank whose
initial contents are arbitrary. The numbered net is unchanged. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open StoredJet (Site)
open StoredBuild (Carry Lists)
open StoredNet (plus rectangle)
open StoredStream (clean lower across)
open Sieve.Pinned (middleInputs)
open Route (Input Tables route)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p q : ℕ} [Fact q.Prime] {N : Input n} {d : Bank}

def compile (A b q : ℕ) [Fact q.Prime] (d : Bank) (B : Lists n) :
    (h : ℕ) → List (Fin n) → Tables n h → ℕ → Carry n (Site n p) → StoredNet.Net (Site n p) Unit
  | 0, _, _, _, _ => StoredNet.scalar (.lit 0)
  | h+1, vs, T, k, C =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := factors (Site n p) A b q d T.lr s
    let c := factors (Site n p) A b q d T.rl t
    let l := compile A b q d B h (left vs) T.ll (k+a.length) (lower B T.rl C a)
    let r := compile A b q d B h (right vs) T.rr (k+c.length) (lower B T.lr C c)
    let x := rectangle q b s t (fun i => across B T.lr T.rl C a (middleInputs n p i))
      (StoredCut.span k a.length) (Nat.succ_pos _)
    let y := rectangle q b t s (fun i => across B T.rl T.lr C c (middleInputs n p i))
      (StoredCut.span k c.length) (Nat.succ_pos _)
    plus (plus (plus l r) x) y

set_option maxHeartbeats 1600000 in
theorem compile_eq (hd : capacity N ≤ d.size) (b : ℕ) (B : Lists n)
    (h : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) :
    let T := (route (clean N) h vs).1
    compile (bits (capacity N)) b q d B h vs T k C = StoredStream.compile q b B h vs T k C := by
  induction h generalizing vs k C with
  | zero => rfl
  | succ h ih =>
    simp only [route,compile,factors_eq (q := q) (Site n p) hd b,ih,StoredStream.compile]

end DyadicRank.StoredHead
