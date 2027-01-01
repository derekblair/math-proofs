import MathProofs.DyadicRank.StoredRetainedArray

/-! Decode only the two thin factors on their respective shores.
A support query uses the global column number even though its result
is written at a local offset. No packet is revisited by the caller. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch fetch_probes)

structure Block where
  rank : ℕ
  coeff : Array ℕ
  mask : Array ℕ

def Block.words (a : Block) := a.coeff.size+a.mask.size

structure Packet where
  data : Block
  next : ℕ
  probes : ℕ

def sourceAt (w : ℕ) (b : Bank) (u : Header) (i : ℕ) :=
  let z := fetch w (u.leftAt+w*i) b
  (z.1.val,z.2)

def targetAt (w : ℕ) (b : Bank) (u : Header) (lo i : ℕ) :=
  Lookup.query u.keysAt w u.hits (lo*u.rank+i) b

def unpack (s w x lo y : ℕ) (b : Bank) : Packet :=
  let u := header s w x b
  let v := collect (sourceAt w b u) (x*u.rank)
  let z := collect (targetAt w b u lo) (y*u.rank)
  ⟨⟨u.rank,v.1,z.1⟩,u.next,u.probes+v.2+z.2⟩

def rate (w : ℕ) := w*(w+1)

theorem unpack_cost (s w x lo y : ℕ) (b : Bank) :
    let z := unpack s w x lo y b
    z.data.words = (x+y)*z.data.rank ∧
    z.probes ≤ 2*w+z.data.words*rate w := by
  let u := header s w x b
  have hl : u.hits.log2 ≤ w := by
    by_cases h : u.hits = 0
    · rw [h]; exact Nat.zero_le _
    exact ((Nat.log2_lt h).mpr (show u.hits < 2^w from Fin.isLt _)).le
  have hc : u.probes = 2*w := by simp [u,header,fetch_probes,two_mul]
  have hs : (collect (sourceAt w b u) (x*u.rank)).2 ≤ x*u.rank*rate w := by
    apply probes
    intro i _
    simp only [sourceAt,fetch_probes]
    exact Nat.le_mul_of_pos_right w (Nat.succ_pos _)
  have ht : (collect (targetAt w b u lo) (y*u.rank)).2 ≤ y*u.rank*rate w :=
    probes fun i _ => (Lookup.probes ..).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl))
  simp only [unpack,Block.words,size,Nat.add_mul]
  exact ⟨trivial,(Nat.add_le_add (Nat.add_le_add hc.le hs) ht).trans_eq (Nat.add_assoc ..)⟩

inductive Tree where
  | tip
  | fork (lr rl : Block) (l r : Tree)

def Tree.words : Tree → ℕ
  | .tip => 0
  | .fork a b l r => (a.words+b.words)+(l.words+r.words)

structure Image where
  tree : Tree
  next : ℕ
  probes : ℕ

def load (w : ℕ) (b : Bank) : ℕ → ℕ → ℕ → ℕ → Image
  | 0, _, _, s => ⟨.tip,s,0⟩
  | d+1, i, a, s =>
    if a < 2 then ⟨.tip,s,0⟩ else
      let k := a/2
      let x := unpack s w k (i+k) (a-k) b
      let y := unpack x.next w (a-k) i k b
      let l := load w b d i k y.next
      let r := load w b d (i+k) (a-k) l.next
      ⟨.fork x.data y.data l.tree r.tree,r.next,(x.probes+y.probes)+(l.probes+r.probes)⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
