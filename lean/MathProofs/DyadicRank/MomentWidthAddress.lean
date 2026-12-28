import MathProofs.DyadicRank.MomentWidthArena

/-! Count and projection addresses and the incidence coefficient.
The externally specified width α remains an explicit parameter. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots Cache.Slots.Deferred Cache.Slots.Deferred.Direct
open Arena Route Sparse

theorem tape_digits (n : ℕ) : tapeWidth n (height n) ≤ 3*bits n := by
  have hn := le_refl (bits n)
  exact (mul_digits (mul_digits (value_digits (height_digits n)) hn) hn).trans (by omega)

theorem ram_digits (n α : ℕ) :
    ramWidth n (height n) α ≤ max α (9+3*bits n) := by
  let o : Order (Fin n) :=
    ⟨Finset.univ.toList,Finset.nodup_toList _,Finset.toList_toFinset _⟩
  have hw := ramWidth_le o α
  rw [depth_eq] at hw
  exact hw.trans (max_le_max le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (clog_digits n)) 9))

def arcCap (h w : ℕ) := ((h+1)*(2*1)+1)*((h+1)*(traffic w+(h+1)+1))

def incidence (h e : ℕ) :=
  let w := wordCap h e
  (h+1)*(4*h+2)*traffic w + arcCap h w

theorem arc_digits (n e : ℕ) :
    arcRate n (word n e) 1 ≤ arcCap (bits n) (wordCap (bits n) (bits e)) := by
  have hd := height_digits n
  have hl : Cache.bits (limit (Fin n)) ≤ bits n+1 := limit_digits n
  have hw := arena_digits n e
  unfold arcRate arcCap probeUnit traffic
  gcongr

theorem entry_digits (n e : ℕ) :
    entryRate n (word n e) ≤ incidence (bits n) (bits e) := by
  dsimp only [entryRate,incidence]
  refine Nat.add_le_add ?_ (arc_digits n e)
  have hd := height_digits n
  have hw := arena_digits n e
  unfold routingEntry rowFee traffic
  gcongr

end DyadicRank.MomentWidth
