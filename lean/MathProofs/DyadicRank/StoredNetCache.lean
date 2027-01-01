import MathProofs.DyadicRank.StoredNetVisit
import MathProofs.DyadicRank.StoredNetProgram
import MathProofs.DyadicRank.StoredBuildStencils
import MathProofs.DyadicRank.StoredPadFamily

/-! Cache both orientations of the lists outside the prime loop.
One specialization uses one field strip in each direction at a cut. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredJet (Site)
open StoredBuild (Carry Lists prepare lower across lower_eq across_eq)
open Route (Input)
open Sieve.Pinned (middleInputs)
variable {n p : ℕ}

def compile (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n) (B : Lists n) :
    ℕ → List (Fin n) → ℕ → Carry n (Site n p) → Net (Site n p) Unit
  | 0, _, _, _ => scalar (.lit 0)
  | d+1, vs, k, C =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := StoredBuild.factors (Site n p) q b N s t
    let c := StoredBuild.factors (Site n p) q b N t s
    let l := compile q b N B d (left vs) (k+a.length) (lower B t C a)
    let r := compile q b N B d (right vs) (k+c.length) (lower B s C c)
    let x := rectangle q b s t (fun i => across B s t C a (middleInputs n p i))
      (StoredCut.span k a.length) (Nat.succ_pos _)
    let y := rectangle q b t s (fun i => across B t s C c (middleInputs n p i))
      (StoredCut.span k c.length) (Nat.succ_pos _)
    plus (plus (plus l r) x) y

theorem compile_eq (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n)
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) :
    compile q b N (prepare N).1 d vs k C = tree q b N d vs k C := by
  induction d generalizing vs k C with
  | zero => rfl
  | succ d ih => simp only [compile,ih,lower_eq,across_eq,tree,cross]

def builder (n p b : ℕ) : StoredPad.Builder n p := fun o N =>
  let B := (prepare N).1
  fun q =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    program (compile (p := p) q.val b N B (depth o) o.vertices 0 (fun _ => []))

end DyadicRank.StoredNet
