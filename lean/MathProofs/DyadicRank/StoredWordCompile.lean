import MathProofs.DyadicRank.StoredWordFactors
import MathProofs.DyadicRank.StoredNetCache

/-! Use the actual two word banks for the child calls and the local
rectangles. Keep the column count alongside the resulting net. -/
noncomputable section
namespace DyadicRank.StoredWord
open StoredJet (Site)
open StoredBuild (Carry Lists lower across)
open StoredNet (Net plus rectangle)
open Sieve.Pinned (middleInputs)
open Route (Input)
variable {n p q b : ℕ} [Fact q.Prime]

def compile (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n) (B : Lists n) :
    ℕ → List (Fin n) → ℕ → Carry n (Site n p) → Net (Site n p) Unit × ℕ
  | 0, _, _, _ => (StoredNet.scalar (.lit 0),0)
  | d+1, vs, k, C =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := factors (Site n p) b q N s t
    let c := factors (Site n p) b q N t s
    let l := compile q b N B d (left vs) (k+a.1.length) (lower B t C a.1)
    let r := compile q b N B d (right vs) (k+c.1.length) (lower B s C c.1)
    let x := rectangle q b s t (fun i => across B s t C a.1 (middleInputs n p i))
      (StoredCut.span k a.1.length) (Nat.succ_pos _)
    let y := rectangle q b t s (fun i => across B t s C c.1 (middleInputs n p i))
      (StoredCut.span k c.1.length) (Nat.succ_pos _)
    (plus (plus (plus l.1 r.1) x) y,l.2+r.2+a.2+c.2)

set_option maxHeartbeats 1400000 in
theorem compile_spec (hq : q ≤ 2^b) (N : Input n) (B : Lists n)
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) :
    (compile q b N B d vs k C).1 = StoredNet.compile q b N B d vs k C ∧
    (compile q b N B d vs k C).2 ≤ StoredPivot.fees q N d vs * rate b := by
  induction d generalizing vs k C with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ d ih =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := StoredBuild.factors (Site n p) q b N s t
    let c := StoredBuild.factors (Site n p) q b N t s
    obtain ⟨ea,ha⟩ := factors_spec (Site n p) hq N s t
    obtain ⟨ec,hc⟩ := factors_spec (Site n p) hq N t s
    obtain ⟨el,hl⟩ := ih (left vs) (k+a.length) (lower B t C a)
    obtain ⟨er,hr⟩ := ih (right vs) (k+c.length) (lower B s C c)
    rw [compile,StoredNet.compile,StoredPivot.fees]
    dsimp only
    unfold a at el
    unfold c at er
    unfold s t at ea ec el er
    simp only [ea,ec,el,er]
    rw [add_mul,add_mul,add_mul]
    exact ⟨by trivial,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hl hr) ha) hc⟩

end DyadicRank.StoredWord
