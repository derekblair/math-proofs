import MathProofs.DyadicRank.StoredIndexViews
import MathProofs.DyadicRank.StoredRootsVector

/-! One immutable image serves all requests. The pointer vector is
streamed once per request, including both roots of each empty panel.
The keys in sorted order still come from the logical list store. -/
noncomputable section
namespace DyadicRank.StoredIndex
open Route (Input Panel)
open StoredFlat (trees nodes)
open StoredTrie (stride buildRate)
open StoredStream (routing)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n e A : ℕ}

structure Space where
  data : Bank
  roots : Bank

def count (n e : ℕ) := max (2*routing n e) (8*n)
def address (n e : ℕ) := StoredTrie.width (count n e)
def endData (n e : ℕ) := 1+count n e*stride (address n e)
def endRoots (n e : ℕ) := 8*n*address n e

structure Fits (n e : ℕ) (s : Space) : Prop where
  data : endData n e ≤ s.data.size
  roots : endRoots n e ≤ s.roots.size

structure Directory (n : ℕ) where
  keys : List (Input n)
  length : ℕ
  space : Space
  fee : ℕ

def install (A : ℕ) (ps : List (Panel n)) (s : Space) : Directory n :=
  let a := forest A (ps.flatMap trees) 1 s.data
  let z := StoredRoots.write A a.1 s.roots
  ⟨ps.map Route.keys,a.1.length,⟨a.2.1,z.1⟩,a.2.2+z.2⟩

def load (A : ℕ) (D : Directory n) :=
  let z := StoredRoots.read A D.length D.space.roots
  (decode A D.space.data D.keys z.1,z.2)

def rootFee (n e : ℕ) := 8*n*StoredRoots.cost (address n e)
def storeFee (n e : ℕ) := 2*routing n e*buildRate (address n e) + rootFee n e

theorem end_lt (n e : ℕ) : endRoots n e ≤ endData n e := by
  have h : address n e ≤ stride (address n e) := by unfold stride; omega
  exact (Nat.mul_le_mul (le_max_right _ _) h).trans (Nat.le_add_left _ _)

set_option maxHeartbeats 1600000 in
theorem install_spec (ps : List (Panel n)) {s : Space} (hs : Fits n e s)
    (hn : nodes (ps.flatMap trees) ≤ 2*routing n e)
    (hl : (ps.flatMap trees).length ≤ 8*n) :
    let A := address n e
    let D := install A ps s
    Window 1 (endData n e) s.data D.space.data ∧
      Window 0 (endRoots n e) s.roots D.space.roots ∧
      D.fee ≤ storeFee n e ∧ (load A D).1 = ps.map StoredPorts.view ∧
      (load A D).2 ≤ rootFee n e := by
  let A := address n e
  let ts := ps.flatMap trees
  let z := forest A ts 1 s.data
  have ha : endData n e < 2^A := StoredTrie.width_spec _
  have hd : 1+nodes ts*stride A ≤ endData n e :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (hn.trans (le_max_left _ _))) _
  obtain ⟨hi,hw,hc⟩ := forest_spec ts (by decide : 0 < 1) (hd.trans hs.data) (hd.trans_lt ha)
  have hk : z.1.length ≤ 8*n := hi.length_eq.symm.trans_le hl
  have hr : z.1.length*A ≤ endRoots n e := Nat.mul_le_mul_right A hk
  obtain ⟨hv,ht,hp⟩ := StoredRoots.write_spec z.1 (roots_fit hi) (hr.trans hs.roots)
    ((hr.trans (end_lt _ _)).trans_lt ha)
  have hf : z.1.length*StoredRoots.cost A ≤ rootFee n e := Nat.mul_le_mul_right _ hk
  refine ⟨hw.widen le_rfl hd,hv.widen le_rfl hr,
    Nat.add_le_add (hc.trans_le (Nat.mul_le_mul_right _ hn)) (ht.trans_le hf),?_⟩
  change (decode A z.2.1 (ps.map Route.keys)
    (StoredRoots.read A z.1.length (StoredRoots.write A z.1 s.roots).1).1 = _ ∧
    (StoredRoots.read A z.1.length (StoredRoots.write A z.1 s.roots).1).2 ≤ _)
  rw [hp]
  exact ⟨decode_eq ps hi,hf⟩

end DyadicRank.StoredIndex
