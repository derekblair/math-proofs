import MathProofs.DyadicRank.MomentOrbitConstant

/-! Under a transitivity promise one pin supplies the signed value
at every coordinate. The output needs no division by the order. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sparse Sieve
open Sieve.Pinned (Rows Role)
variable {n r p : ℕ}

def oneProfile (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (x : Fin n) (old : BankWord n M p) :
    (Coordinate n p → ℤ) × ℕ :=
  let key : Coordinate n p := (.inl false,x)
  let t := runPins PrimeTable.framedTree A α o N hr hr' M w {key} old
  (fun _ => t.1 ⟨key,Finset.mem_singleton_self _⟩,t.2)

set_option maxHeartbeats 1000000 in
theorem oneProfile_spec (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (ht : EqualSites N w) (x : Fin n) (old : BankWord n M p) :
    let t := oneProfile A α o N hr hr' M w x old
    t.1 = (fun j => Pinned.entry N w j.1 j.2) ∧
      t.2 ≤ pinsFast n A α (Arena.entries N) r M p 1 := by
  obtain ⟨he,hc⟩ := runPins_fast A α o N hr hr' hn M w hm hw hp {(.inl false,x)} old
  rw [Finset.card_singleton] at hc
  simp only [oneProfile,he]
  exact ⟨funext (fun j => equal_entries o hn hm hw ht (.inl false) j.1 x j.2),hc⟩

def writeOne (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (x : Fin n) (old : BankWord n M p) :=
  sendProfile M (oneProfile A α o N hr hr' M w x old)

end DyadicRank.Cache.Slots.Deferred.Direct
