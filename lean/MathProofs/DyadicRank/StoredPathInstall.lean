import MathProofs.DyadicRank.StoredPathCursor
import MathProofs.DyadicRank.StoredIndexBank

/-! The previous address width suffices with one routing allowance
of node records and one slot per directed panel. Neither the stream
writer nor the reader needs a vector of logical roots. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Input route)
open StoredFlat (panels)
open StoredIndex (Space address count)
open StoredStream (clean routing)
open StoredTrie (stride)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n e : ℕ} {s : Space}

def dataEnd (n e : ℕ) := 1+routing n e*stride (address n e)
def rootEnd (n e : ℕ) := 4*n*address n e

structure Fits (n e : ℕ) (s : Space) : Prop where
  data : dataEnd n e ≤ s.data.size
  roots : rootEnd n e ≤ s.roots.size

theorem widths (n e : ℕ) :
    n ≤ 2^address n e ∧ dataEnd n e < 2^address n e ∧ rootEnd n e < 2^address n e := by
  have ha : StoredIndex.endData n e < 2^address n e := StoredTrie.width_spec _
  have hc : n ≤ count n e := (show n ≤ 8*n by omega).trans (le_max_right _ _)
  have hr : routing n e ≤ count n e :=
    (show routing n e ≤ 2*routing n e by omega).trans (le_max_left _ _)
  have hh : n ≤ count n e*stride (address n e) :=
    hc.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have ht : rootEnd n e ≤ StoredIndex.endRoots n e := Nat.mul_le_mul_right _ (by omega)
  exact ⟨(hh.trans (Nat.le_add_left _ _)).trans ha.le,
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _).trans_lt ha,
    (ht.trans (StoredIndex.end_lt n e)).trans_lt ha⟩

theorem fits_of_index (h : StoredIndex.Fits n e s) : Fits n e s := by
  have hr : routing n e ≤ count n e :=
    (show routing n e ≤ 2*routing n e by omega).trans (le_max_left _ _)
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _).trans h.data,
    (Nat.mul_le_mul_right _ (show 4*n ≤ 8*n by omega)).trans h.roots⟩

def roots (n e : ℕ) := 4*n*StoredRoots.cost (address n e)
def setup (n e : ℕ) := routing n e*rate (address n e)+roots n e

def start (m : Bank) : Cursor := ⟨m,0,0⟩

def install (o : Order (Fin n)) (N : Input n) (e : ℕ) (s : Space) :=
  stream (address n e) N (depth o) o.vertices ⟨1,s.data,0⟩ (start s.roots)

set_option maxHeartbeats 1800000 in
theorem install_spec (o : Order (Fin n)) (N : Input n) (hs : Fits n (Arena.entries N) s) :
    let e := Arena.entries N
    let t := route (clean N) (depth o) o.vertices
    let z := install o (clean N) e s
    Window 1 (dataEnd n e) s.data z.1.mem ∧ Window 0 (rootEnd n e) s.roots z.2.bank ∧
      z.1.fee+z.2.fee ≤ setup n e ∧
      ∃ u, Reads (address n e) z.1.mem (start z.2.bank) (panels n (depth o) t.1) u ∧
        u.fee ≤ roots n e := by
  let e := Arena.entries N
  let A := address n e
  let v : Heap := ⟨1,s.data,0⟩
  let b := build A (clean N) (depth o) o.vertices v
  obtain ⟨hn,hd,hr⟩ := widths n e
  have hm : Room A v (routing n e) := ⟨Nat.zero_lt_one,hs.data,hd⟩
  obtain ⟨ht,hf⟩ := build_spec hn (clean N) (depth o) o.vertices
    (hm.less (StoredStream.routing_le o N))
  have hg : Step A v b.2 (routing n e) := ht.more (StoredStream.routing_le o N)
  have hk : b.1.length ≤ 4*n := hf.length_eq.symm.trans_le (StoredFlat.panels_le o _)
  have hl : b.1.length*A ≤ rootEnd n e := Nat.mul_le_mul_right A hk
  have hu : b.1.length*StoredRoots.cost A ≤ roots n e := Nat.mul_le_mul_right _ hk
  obtain ⟨hw,hc,he⟩ := StoredRoots.write_spec b.1 (forest_fits hf) (hl.trans hs.roots)
    (hl.trans_lt hr)
  obtain ⟨ha,hb⟩ := dump_spec A b.1 (start s.roots)
  let a := StoredRoots.write A b.1 s.roots
  change (dump _ _ _).bank = a.1 at ha
  change (dump _ _ _).fee = 0+a.2 at hb
  have hv : StoredRoots.scan A a.1 b.1.length 0 = (b.1,b.1.length*StoredRoots.cost A) := he
  obtain ⟨u,hi,hp⟩ := reads_spec hf (start a.1) (congrArg Prod.fst hv)
  change u.fee = 0+(StoredRoots.scan A a.1 b.1.length 0).2 at hp
  rw [hv,Nat.zero_add] at hp
  dsimp only [install]
  rw [stream_eq]
  change Window _ _ _ b.2.mem ∧ Window _ _ _ (dump A b.1 (start s.roots)).bank ∧
    b.2.fee+(dump A b.1 (start s.roots)).fee ≤ _ ∧
    ∃ u, Reads A b.2.mem (start (dump A b.1 (start s.roots)).bank) _ u ∧ _
  rw [ha,hb,Nat.zero_add]
  have hd' : b.2.fee ≤ routing n e*rate A := (hg.cost.trans_eq (Nat.zero_add _))
  exact ⟨hg.edit.widen le_rfl hg.bound,hw.widen le_rfl hl,
    Nat.add_le_add hd' (hc.trans_le hu),u,hi,hp.trans_le hu⟩

end DyadicRank.StoredPath
