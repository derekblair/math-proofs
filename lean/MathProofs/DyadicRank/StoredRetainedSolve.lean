import MathProofs.DyadicRank.StoredRetainedLists
import MathProofs.DyadicRank.StoredRetainedPlayback

/-! A single result frame suffices for the injection total and all
signed weighted pins. On an empty host no padding is needed. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBit StoredLift StoredBody
variable {n p r M : ℕ} (N : Route.Input n) (o : Order (Fin n)) (z : Pattern.Weight p n)

def shape (N : Route.Input n) (p M : ℕ) : Shape := ⟨n,Arena.entries N,M,p⟩

def answers (r M : ℕ) : Request p n → ℤ :=
  if hn : 0 < n then
    let s := shape N p M
    let x := fromLists N o ⟨0,hn⟩ r s.digits
    let t := deliver (s := s) z (x.issues (s := s))
    fun j => (Pins.read s.radius t.result (position j)).1
  else fun _ => 0

theorem answers_eq (hr : 1 ≤ r) (hp : 3 ≤ p) (hn : ∀ x, x ∉ N x)
    (hb : DyadicRank.bounded (Sparse.host N) r (depth o) o.vertices) (hz : ∀ j, (z j).natAbs ≤ M)
    (j : Request p n) : answers N o z r M j = target N z j := by
  rw [answers]
  split
  · rename_i h
    let s := shape N p M
    let x := fromLists N o ⟨0,h⟩ r s.digits
    have hx : x.Valid r s.digits := (ready N o _ _ hr hn hb).1
    refine Eq.trans (congrArg (fun t : StoredBody.State (StoredBody.wide s) =>
      (Pins.read s.radius t.result (position j)).1) (Input.deliver_eq (s := s) z x)) ?_
    exact congrArg Prod.fst (x.signed (s := s) z hx hp hz j)
  · rename_i h
    have he : Raw.maps (Pattern.edges p) N true = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro f _
      have := (f none).isLt
      omega
    cases j with
    | none => simp [target,he,Raw.mass]
    | some j => have := j.2.isLt; omega

theorem solve (hr : 1 ≤ r) (hp : 3 ≤ p) (hn : ∀ x, x ∉ N x)
    (hb : DyadicRank.bounded (Sparse.host N) r (depth o) o.vertices) (hz : ∀ j, (z j).natAbs ≤ M) :
    let f := answers N o z r M
    f none = Raw.mass (Raw.maps (Pattern.edges p) N true) z ∧
      ∀ j, f (some j) = Pattern.target N z j :=
  ⟨answers_eq N o z hr hp hn hb hz none,fun j => answers_eq N o z hr hp hn hb hz (some j)⟩

end DyadicRank.StoredRetained
