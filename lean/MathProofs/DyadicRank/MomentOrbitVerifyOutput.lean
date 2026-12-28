import MathProofs.DyadicRank.MomentOrbitVerifyTest

/-! Refusal returns no array and pays only for the gate. Acceptance
uses the charged single-key schedule for the complete dense array. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Cache.Slots.Deferred.Direct
open Cache (readInts)
open Route Sparse Sieve
open Sieve.Pinned (Rows Role Preserves)
open Batch (bits)
variable {n r p : ℕ}

def verifyOne (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (e : Equiv.Perm (Fin n)) (x : Fin n) (old : BankWord n M p) :=
  let g := oneGate α M N w e x
  if g.1 then
    let t := writeOne A α o N hr hr' M w x old
    (some t.1,g.2+t.2)
  else (none,g.2)

set_option maxHeartbeats 1000000 in
theorem verifyOne_spec (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (e : Equiv.Perm (Fin n)) (x : Fin n) (old : BankWord n M p) :
    let t := verifyOne A α o N hr hr' M w e x old
    let m := Arena.entries N
    let L := gateLimit n m p α M
    (Preserves N w e ∧ OneCycle e →
      ∃ a, t.1 = some a ∧ readInts (Role p) (Fin n) a = Matrix.of (Pinned.entry N w) ∧
        a.size = (2+p)*n ∧ t.2 ≤ L + (pinFixed n A α m r M p + pinMarginal n α r M p +
          dense n p (bits n) (bits M))) ∧
    (¬ (Preserves N w e ∧ OneCycle e) → t = (none,(oneGate α M N w e x).2) ∧ t.2 ≤ L) := by
  have hg := oneGate_le α M N w e x
  constructor
  · intro h
    have ha := (oneGate_iff α M N w e x).mpr h
    obtain ⟨he,hs,hb⟩ := writeOne_bound A α o N hr hr' hn M w hm hw hp (oneGate_sound ha) x old
    dsimp only [verifyOne]
    rw [ite_eq_left ha]
    exact ⟨_,rfl,he,hs,Nat.add_le_add hg hb⟩
  · intro h
    have ha := mt (oneGate_iff α M N w e x).mp h
    dsimp only [verifyOne]
    rw [ite_eq_right ha]
    exact ⟨rfl,hg⟩

end DyadicRank.MomentWidth
