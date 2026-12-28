import MathProofs.DyadicRank.FlatInPlaceCircuit

/-! The traffic fee includes the absolute address on every bit
probe and the carry columns used to check the planned end. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
variable {b : Bank} {A : ℕ} {ops : List Op}

def traffic (A probes columns : ℕ) := (A+2)*probes+columns

theorem port_bound (hb : b.size+1 = 2^A) (ho : positive ops) :
    let u := circuit A (beginAt b) ops
    (u.1.1.1 = true ↔ cursorWidth (footprint ops) ≤ A) ∧
      traffic A u.1.2 u.2 ≤ traffic A (ops.length*(7*b.size))
        (ops.length*reserveFee A 0 ops.length 0) ∧
      (u.1.1.1 = true →
        u.1.1.2 = (drive (beginAt b) ops).1 ∧ Window 0 (footprint ops) b u.1.1.2.data ∧
        traffic A u.1.2 u.2 ≤ traffic A (allowance ops)
          (ops.length*reserveFee A 0 ops.length 0)) := by
  have h : Valid (beginAt b) start := initial_valid b
  obtain ⟨hr,hp,hc⟩ := h.circuit_spec ho hb ops.length (Nat.zero_add _).le
  dsimp only
  rw [hr] at hp ⊢
  refine ⟨fixed_width hb ho,Nat.add_le_add (Nat.mul_le_mul_left _ hp) hc,?_⟩
  intro he
  obtain ⟨_,hu,hw,hq,_⟩ := fixed_spec ho ((fixed_iff b ho).mp he)
  exact ⟨hu,hw,Nat.add_le_add (Nat.mul_le_mul_left _ hq) hc⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
