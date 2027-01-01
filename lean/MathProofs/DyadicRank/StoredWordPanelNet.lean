import MathProofs.DyadicRank.StoredWordPanelFeed
import MathProofs.DyadicRank.StoredWordStencil
import MathProofs.DyadicRank.StoredNetCache

/-! Specialization reads only the two list orientations and the
routed panels. The original graph is absent from the recursion. -/
noncomputable section
namespace DyadicRank.StoredStream
open StoredJet (Site)
open StoredBuild (Carry Lists)
open StoredNet (Net plus rectangle)
open Sieve.Pinned (middleInputs)
open Route (Input Tables route)
variable {n p q b : ℕ} [Fact q.Prime]

def compile (q : ℕ) [Fact q.Prime] (b : ℕ) (B : Lists n) :
    (d : ℕ) → List (Fin n) → Tables n d → ℕ → Carry n (Site n p) → Net (Site n p) Unit
  | 0, _, _, _, _ => StoredNet.scalar (.lit 0)
  | d+1, vs, T, k, C =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := factors (Site n p) b q T.lr s
    let c := factors (Site n p) b q T.rl t
    let l := compile q b B d (left vs) T.ll (k+a.length) (lower B T.rl C a)
    let r := compile q b B d (right vs) T.rr (k+c.length) (lower B T.lr C c)
    let x := rectangle q b s t (fun i => across B T.lr T.rl C a (middleInputs n p i))
      (StoredCut.span k a.length) (Nat.succ_pos _)
    let y := rectangle q b t s (fun i => across B T.rl T.lr C c (middleInputs n p i))
      (StoredCut.span k c.length) (Nat.succ_pos _)
    plus (plus (plus l r) x) y

set_option maxHeartbeats 1400000 in
theorem compile_eq (hq : q ≤ 2^b) (N : Input n) (B : Lists n)
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) :
    compile q b B d vs (route (clean N) d vs).1 k C =
      StoredNet.compile q b N B d vs k C := by
  induction d generalizing vs k C with
  | zero => rfl
  | succ d ih =>
    simp only [route,compile,lower_eq,across_eq,factors_eq (Site n p) hq N,ih,StoredNet.compile]

end DyadicRank.StoredStream
