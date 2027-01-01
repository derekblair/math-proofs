import MathProofs.DyadicRank.StoredBuildStencils
import MathProofs.DyadicRank.StoredBuildProgram

/-! Both sibling strips and the two child functions are bound
outside the function on lists of merged rows. Each prime gets a
new specialization. The two sorted directions are common to all. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Route (Input)
open StoredJet (Site Family)
open Sieve.Pinned (middleInputs)
variable {n p : ℕ}

def compileCuts (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n) (B : Lists n) :
    ℕ → List (Fin n) → ℕ → Carry n (Site n p) →
      List (Row n (Site n p)) → Block (Site n p)
  | 0, _, _, _ => fun _ => .zero
  | d+1, vs, k, C =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let u := factors (Site n p) q b N s t
    let w := factors (Site n p) q b N t s
    let l := compileCuts q b N B d (left vs) (k+u.length) (lower B t C u)
    let r := compileCuts q b N B d (right vs) (k+w.length) (lower B s C w)
    let a := across B s t C u
    let e := across B t s C w
    fun zs =>
      .add (.add (.add (l zs) (r zs))
        (rectangle s t (StoredCut.span k u.length) (fun i => a (zs.get i))))
        (rectangle t s (StoredCut.span k w.length) (fun i => e (zs.get i)))

theorem compileCuts_eq (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n)
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) :
    compileCuts q b N (prepare N).1 d vs k C = fun zs => tree q b N zs d vs k C := by
  induction d generalizing vs k C with
  | zero => rfl
  | succ d ih =>
    simp only [compileCuts,ih,lower_eq,across_eq,tree,cross]

def cached (o : Order (Fin n)) (N : Input n) (p b : ℕ) : Family n p :=
  let B := (prepare N).1
  fun q =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    let F := compileCuts (p := p) q.val b N B (depth o) o.vertices 0 (fun _ => [])
    (sieve p (middleInputs n p) F).program

theorem cached_eq (o : Order (Fin n)) (N : Input n) (p r b : ℕ) :
    cached o N p b = family o N p r b := by
  funext q
  simp only [cached,compileCuts_eq,family,build]

end DyadicRank.StoredBuild
