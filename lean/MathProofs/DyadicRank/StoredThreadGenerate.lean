import MathProofs.DyadicRank.StoredThreadPlan
import MathProofs.DyadicRank.StoredPathIssue

/-! Both uses have a fixed capacity computed from the input size.
Only the maximum is needed. Frame traffic is paid once. -/
noncomputable section
namespace DyadicRank.StoredThread
open StoredPath (Plan)
open StoredIndex (Space)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n : ℕ} {s : Space} {g d : Bank} {N : Route.Input n}

def space (n e : ℕ) := max (slots (n+n) (e+2*n)) (StoredDispatch.space n e)

def generate (o : Order (Fin n)) (e p b r : ℕ) (g d : Bank) (s : Space) :
    Plan n p × Scratch :=
  let a := StoredRaw.read n e g
  let z := launch o a.1 e p b r d s
  (⟨z.1.atPrime,a.2+z.1.cost⟩,z.2)

theorem generate_spec (o : Order (Fin n)) (p b r : ℕ) (hg : MomentStream.Encoded N g)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s)
    (hd : space n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let z := generate o e p b r g d s
    z.1 = StoredPath.generate o e p b r g z.2.mem s ∧
      StoredDispatch.space n e ≤ z.2.mem.size ∧ z.2.cost ≤ extra (n+n) (e+2*n) := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  obtain ⟨he,hw,hc⟩ := launch_spec o N p b r hs ha
  dsimp only [generate,StoredPath.generate]
  rw [StoredRaw.read_spec hg]
  dsimp only
  rw [he]
  exact ⟨rfl,hb.trans_eq hw.size.symm,hc⟩

end DyadicRank.StoredThread
