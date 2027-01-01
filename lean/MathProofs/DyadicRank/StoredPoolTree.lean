import MathProofs.DyadicRank.StoredPoolBound

/-! Sum the directed calls at every split. The raw volume,
including repetitions, partitions exactly over the source halves. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)

open Batch (bits bits_mono)
open Project (allowance)

def totalPrice (q w h : ℕ) (N : Rows) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | d+1, xs =>
    if xs.length < 2 then 0 else
      let u := left xs
      let v := right xs
      (fullPrice q w h N (span v) u + fullPrice q w h N (span u) v) +
        (totalPrice q w h N d u + totalPrice q w h N d v)

variable {r q h d L : ℕ} {N : Rows} {xs : List ℕ}

theorem totalPrice_le (hr : 1 ≤ r) (hd : d ≤ h) (hx : xs.length ≤ 2^d)
    (hp : (tree (Raw.compact N) (pick q) h d xs).peak ≤ r)
    (hl : bits (volume N xs) ≤ L) (w : ℕ) :
    totalPrice q w h N d xs ≤ d*((3*(h+1)+2)*allowance w r L xs.length (volume N xs)) := by
  induction d generalizing xs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [tree] at hp
    rw [totalPrice]
    split
    · exact Nat.zero_le _
    · rename_i hs
      rw [ite_eq_right hs] at hp
      simp only [splitGrid,max_le_iff] at hp
      obtain ⟨h₁,h₂,h₃,h₄⟩ := half_size (by omega : 2 ≤ xs.length) hx
      have hv := volume_append N (left xs) (right xs)
      rw [halves] at hv
      have ha := (bits_mono (show volume N (left xs) ≤ volume N xs by omega)).trans hl
      have hb := (bits_mono (show volume N (right xs) ≤ volume N xs by omega)).trans hl
      have hd' : d ≤ h := by omega
      have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hd'
      refine (Nat.add_le_add (Nat.add_le_add (direction_le w hr h₁ (h₂.trans hw) hp.1.1 ha)
        (direction_le w hr h₃ (h₄.trans hw) hp.1.2 hb))
        (Nat.add_le_add (ih hd' h₂ hp.2.1 ha) (ih hd' h₄ hp.2.2 hb))).trans_eq ?_
      rw [← Nat.mul_add,Project.partition,← Nat.mul_add,← Nat.mul_add,Project.partition,
        Nat.succ_mul d,Nat.add_comm]

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
