import MathProofs.DyadicRank.MomentPinSolve

/-! Return the entire signed array, including zeros outside the
degree masks and values replicated from the middle representatives. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Sieve
open Sieve.Pinned (Rows Role)
variable {n r p : ℕ}

set_option maxHeartbeats 1000000 in
theorem sparseProfile_spec (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (old : BankWord n M p) :
    let y := sparseProfile A α o N hr hr' M w old
    y.1 = (fun j => Pinned.entry N w j.1 j.2) ∧ y.2 ≤ sparseBudget A α r M N w := by
  have ha := sparseFront_le α N hw
  by_cases hg : pinGate (pinDegrees N) M w = true
  · obtain ⟨he,hc⟩ := runPins_fast A α o N hr hr' hn M w hm hw hp
      (sparsePins (pinDegrees N) M w) old
    dsimp only [sparseProfile,sparseBudget]
    rw [(surveyPins_spec N).1,ite_eq_left hg,ite_eq_left hg]
    dsimp only
    rw [(keyPass_spec M w).2.2,he]
    exact ⟨restoreSparse_eq N hw hg,
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha (testColumns_le hw)) _) hc⟩
  · simp only [sparseProfile,sparseBudget,(surveyPins_spec N).1,ite_eq_right hg]
    exact ⟨funext (fun j => (pinGate_zero N hw hg j).symm),ha⟩

def writeSparse (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (old : BankWord n M p) :=
  sendProfile M (sparseProfile A α o N hr hr' M w old)

set_option maxHeartbeats 1000000 in
theorem writeSparse_spec (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (old : BankWord n M p) :
    let t := writeSparse A α o N hr hr' M w old
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧
      t.2 ≤ sparseBudget A α r M N w + sendFee (outputBits n M p+1) ((2+p)*n) :=
  sendProfile_spec o N hn w hm hw (sparseProfile A α o N hr hr' M w old)
    0 (sparseBudget A α r M N w) (sparseProfile_spec A α o N hr hr' hn M w hm hw hp old)

end DyadicRank.Cache.Slots.Deferred.Direct
