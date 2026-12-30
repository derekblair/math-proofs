import MathProofs.DyadicRank.StoredInputRead

/-! A packer for callers supplying lists and a permutation. Neither
write assumes cleared storage. The graph and order readers recover
every occurrence, and the suffix beyond the last null is unchanged. -/
noncomputable section
namespace DyadicRank.StoredInput
open Batch (bits lt_two_pow)
open MomentStream (line)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n : ℕ} {d : Bank}

def write (o : Order (Fin n)) (N : Input n) (d : Bank) : Bank × ℕ :=
  let e := Arena.entries N
  let z := StoredRaw.write N d
  let t := StoredHead.write (line o.vertices []) (addr (width n e) (MomentStream.size n e)) z.1
  (t.1,z.2+t.2.2)

def stamp (n e : ℕ) := StoredRaw.stamp n e + (n+1)*StoredHead.stamp (width n e) n

theorem write_spec (o : Order (Fin n)) (N : Input n) (hd : size n (Arena.entries N) ≤ d.size) :
    let z := write o N d
    Window 0 (size n (Arena.entries N)) d z.1 ∧ Image o N z.1 ∧
      z.2 = stamp n (Arena.entries N) := by
  let e := Arena.entries N
  have hk : MomentStream.size n e ≤ size n e := Nat.le_add_right _ _
  obtain ⟨hw,hr,hc⟩ := StoredRaw.write_spec N (hk.trans hd)
  have hl : (line o.vertices []).length = n+1 := by
    simp only [line,List.length_append,List.length_map,List.length_cons,List.length_nil,
      Arena.length_eq]
  have hs : MomentStream.size n e + (line o.vertices []).length*bits n = size n e := by
    rw [hl,size]
  obtain ⟨ht,ho,_,hf⟩ := StoredHead.write_spec _
    (hs.trans_le (hd.trans_eq hw.size.symm)) (hs.trans_lt (lt_two_pow _))
  rw [hs] at ht
  rw [hl] at hf
  exact ⟨(hw.widen le_rfl hk).trans (ht.widen (Nat.zero_le _) le_rfl),
    ⟨preserve hr ht,ho⟩,congrArg₂ Nat.add hc hf⟩

theorem roundtrip (o : Order (Fin n)) (N : Input n) (hd : StoredThread.space n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let z := write o N d
    let x := read n e z.1
    let y := StoredRaw.read n e z.1
    x.1 = o.vertices ∧ y.1 = N ∧ Window 0 (size n e) d z.1 ∧
      z.2+x.2+y.2 = stamp n e+price n e+StoredRaw.price n e := by
  obtain ⟨hw,hi,hc⟩ := write_spec o N ((size_le _ _).trans hd)
  dsimp only
  rw [read_spec hi,StoredRaw.read_spec hi.1,hc]
  exact ⟨rfl,rfl,hw,rfl⟩

end DyadicRank.StoredInput
