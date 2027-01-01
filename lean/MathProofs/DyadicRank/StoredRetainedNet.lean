import MathProofs.DyadicRank.StoredRetainedNumeral

/-! Traverse an already decoded store. The original lists still
provide the two internal adjacency actions at a split. The arithmetic
program is independent of the collision word, weights and marks. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredNet
open StoredJet (Site)
open StoredBuild (Carry child)
variable {n p : ℕ}

def assemble (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Route.Input n) :
    (d : ℕ) → Hier.Store (Fin n) (ZMod q) d → List (Fin n) →
      ℕ → Carry n (Site n p) → Net (Site n p) Unit
  | 0, _, _, _, _ => scalar (.lit 0)
  | d+1, A, vs, k, C =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := literals (Site n p) b A.lr
    let c := literals (Site n p) b A.rl
    let l := assemble q b N d A.ll (left vs) (k+a.length) (child N t C a)
    let r := assemble q b N d A.rr (right vs) (k+c.length) (child N s C c)
    plus (plus (plus l r) (cross q b N s t k C a)) (cross q b N t s k C c)

end DyadicRank.StoredRetained
