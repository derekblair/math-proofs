import MathProofs.DyadicRank.FlatSupplyPrice
import MathProofs.DyadicRank.FlatRelocateRetry

/-! A state carries just the two capacities and the current bank.
The length model and the peak bound are specification data only. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {m c s d : ℕ} {a : Pool m c} {t : Demand} {b : Bank}

def width (m c : ℕ) := cursorWidth (stop 0 m c)

structure State where
  slots : ℕ
  bits : ℕ
  data : Bank

structure Present (b : Bank) (a : Pool m c) (t : Demand) : Prop where
  image : Image 0 a b
  lengths : Matches a t
  size : b.size+1 = 2^width m c

def Valid (v : State) (t : Demand) := ∃ a : Pool v.slots v.bits, Present v.data a t

def initialState : State := ⟨0,0,#[]⟩

theorem initial_valid : Valid initialState start := by
  have hs : stop 0 0 0 ≤ (#[] : Bank).size := by simp [stop,base]
  have hz : ∀ i < (#[] : Bank).size, (#[] : Bank)[i]? = some (narrow 1 0) :=
    fun i hi => (Nat.not_lt_zero i hi).elim
  have he : width 0 0 = 0 := by
    simp only [width,stop,base,Nat.zero_mul,Nat.add_zero]
    decide
  refine ⟨(boot 0 0).1,⟨⟨(boot_spec 0 0).1,?_,?_⟩,initial 0 0,?_⟩⟩
  · exact zero_slice (k := 0) (n := 0*cursorWidth 0) (by simp) hz
  · exact zero_slice (k := base 0 0 0) (n := 0) hs hz
  · change 1 = 2^width 0 0
    rw [he,pow_zero]

theorem Present.bound (h : Present b a t) : b.size ≤ 2*stop 0 m c := by
  have hs := (supply (Packed.vertex_fit (stop 0 m c))).2.1
  have hu := hs.totals.1
  have hb := hs.size.trans_le hs.high
  have he := h.size
  unfold width at he
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
