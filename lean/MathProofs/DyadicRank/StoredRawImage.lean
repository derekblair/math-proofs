import MathProofs.DyadicRank.StoredRawRead
import MathProofs.DyadicRank.StoredHeadWrite

/-! Initialize an arbitrary old input bank from the supplied lists.
Its suffix is preserved even when the host or a row is empty. -/
noncomputable section
namespace DyadicRank.StoredRaw
open Batch (bits lt_two_pow)
open MomentStream (stream width size length_eq raw_eq Encoded)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n : ℕ} {a : Bank}

def write (N : Input n) (a : Bank) : Bank × ℕ :=
  let z := StoredHead.write (stream N (List.finRange n)) (addr (width n (Arena.entries N)) 0) a
  (z.1,z.2.2)

def stamp (n e : ℕ) := (n+e)*StoredHead.stamp (width n e) n

theorem write_spec (N : Input n) (ha : size n (Arena.entries N) ≤ a.size) :
    let z := write N a
    Window 0 (size n (Arena.entries N)) a z.1 ∧ Encoded N z.1 ∧
      z.2 = stamp n (Arena.entries N) := by
  have hl : (stream N (List.finRange n)).length = n+Arena.entries N := by
    rw [length_eq,List.length_finRange,raw_eq]
  have hs : 0+(stream N (List.finRange n)).length*bits n = size n (Arena.entries N) := by
    rw [hl,Nat.zero_add,size]
  obtain ⟨hw,hr,_,hc⟩ :=
    StoredHead.write_spec _ (hs.trans_le ha) (hs.trans_lt (lt_two_pow _))
  rw [hs] at hw
  rw [hl] at hc
  exact ⟨hw,hr,hc⟩

theorem roundtrip (N : Input n) (ha : size n (Arena.entries N) ≤ a.size) :
    let e := Arena.entries N
    let z := write N a
    let t := read n e z.1
    t.1 = N ∧ Window 0 (size n e) a z.1 ∧ z.2+t.2 = stamp n e+price n e := by
  obtain ⟨hw,hr,hc⟩ := write_spec N ha
  dsimp only
  rw [read_spec hr,hc]
  exact ⟨rfl,hw,rfl⟩

end DyadicRank.StoredRaw
