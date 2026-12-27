import MathProofs.DyadicRank.ReservationCount

/-! Check both available lengths before issuing a destination
write. The caller may lend larger arrays containing arbitrary
old words. The two sizes themselves must fit their ports. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Packed (headWidth dataWidth imageCount payloadBits)
open Arena (narrow narrow_ok)
open Cache.Slots.Deferred (before before_spec)
open Route (Input)
variable {n p : ℕ}

structure Banks (n : ℕ) where
  table : Packed.Table n
  heads : table.headers.size < 2^headWidth n
  data : table.images.size < 2^dataWidth n

def fits (a : Banks n) (s : Lengths n) : Bool :=
  !(before (narrow _ a.table.headers.size) s.heads).1 &&
  !(before (narrow _ a.table.images.size) s.data).1

def Enough (a : Banks n) (N : Input n) (p : ℕ) : Prop :=
  (eligible N p).card ≤ a.table.headers.size ∧ imageCount N p ≤ a.table.images.size

theorem fits_iff (a : Banks n) (N : Input n) (p : ℕ) :
    fits a (measure (Scratch.padded N p) p).1.sink.out = true ↔ Enough a N p := by
  obtain ⟨_,he,hu,_⟩ := measure_spec N p
  simp [fits,before_spec,narrow_ok _ _ a.heads,narrow_ok _ _ a.data,he,hu,Enough]

/-- The two observed words minimize each bank separately. -/
theorem least (N : Input n) (p : ℕ) :
    let s := (measure (Scratch.padded N p) p).1.sink.out
    payloadBits n s.heads.val s.data.val = payloadBits n (eligible N p).card (imageCount N p) ∧
    ∀ a : Banks n, Enough a N p →
      payloadBits n s.heads.val s.data.val ≤
        payloadBits n a.table.headers.size a.table.images.size := by
  obtain ⟨_,he,hu,_⟩ := measure_spec N p
  dsimp only
  rw [he,hu]
  exact ⟨rfl,fun _ h => Nat.add_le_add (Nat.mul_le_mul_right _ h.1)
    (Nat.mul_le_mul_right _ h.2)⟩

end DyadicRank.Sieve.Pinned.Discovery.Reservation
