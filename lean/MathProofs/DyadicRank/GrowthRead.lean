import MathProofs.DyadicRank.GrowthIndex
import MathProofs.DyadicRank.NeighborSweep

/-! Drop the stamps but keep the whole allocated array. The
directory ends, not the array size, stop both forward reads. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Growth
open Arena (Word narrow narrow_ok)
open Neighbor (Directory Index read collect sweep)
open Route (Input)
open Packed (headWidth)
variable {n p L : ℕ} {N : Input n}

structure Source (n : ℕ) where
  dir : Directory n
  block : Block (Fin n) (headWidth n)
  used : Word (headWidth n)
  raw : ℕ

def view (a : Source n) : Index n := ⟨a.dir,a.block.data⟩

def source (N : Input n) (p : ℕ) : Source n :=
  if p = 0 then ⟨#[],start _ _,narrow _ 0,0⟩ else
    let w := build N
    ⟨w.dir,w.row.block,w.row.pos,w.row.raw⟩

structure Agrees (a : Source n) (s : Index n × ℕ) : Prop where
  dir : a.dir = s.1.dir
  block : Holds a.block s.1.data
  used : a.used.val = s.1.data.size
  raw : a.raw = s.2

theorem source_spec (N : Input n) (p : ℕ) : Agrees (source N p) (Forward.source N p) := by
  by_cases hp : p = 0
  · rw [source,Forward.source,ite_eq_left hp,ite_eq_left hp]
    exact ⟨rfl,start_holds _ _,narrow_ok _ 0 (by positivity),rfl⟩
  · have h := build_spec N
    rw [source,Forward.source,ite_eq_right hp,ite_eq_right hp]
    exact ⟨h.dir,h.row.block,h.row.cursor,h.row.count⟩

theorem read_eq (N : Input n) (hp : p ≠ 0) (x : Fin n) {S : Type}
    (step : Fin n → S → S) (s : S) :
    read (view (source N p)) x step s = read (Forward.source N p).1 x step s := by
  have h := source_spec N p
  have ha := (Forward.source_spec N hp).1
  let v := Neighbor.bounds (Forward.source N p).1.dir x
  let ys := (Neighbor.keep (Forward.mirror N x)).reverse
  have hs : Neighbor.Stores (Forward.source N p).1.data v ys := ha.rows x
  rw [Neighbor.read_spec ha,Neighbor.keys_keep,Neighbor.read]
  have hd : (view (source N p)).dir = (Forward.source N p).1.dir := h.dir
  rw [hd]
  refine (Neighbor.ascend_spec (fun j => (source N p).block.data[j]?)
    (fun t y => step y t) v.2 v.1 s ys hs.stop ?_).trans
    (Neighbor.reverse_fold step (Neighbor.keep (Forward.mirror N x)) s)
  intro j hj
  have hi : v.1.val+j < (Forward.source N p).1.data.size :=
    (Nat.add_lt_add_left hj _).trans_le (hs.stop.symm.trans_le hs.live)
  exact (h.block.read _ hi).trans (hs.segment.2 j hj)

theorem collect_eq (N : Input n) (hp : p ≠ 0) (x : Fin n) (heads : Linked.Heads n) :
    collect (view (source N p)) x heads = collect (Forward.source N p).1 x heads := by
  simp only [collect,read_eq N hp]

theorem sweep_eq (N : Input n) (p fixed stride : ℕ) (w : Packed.Builder n L) :
    sweep (view (source N p)) p fixed stride w =
      sweep (Forward.source N p).1 p fixed stride w := by
  by_cases hp : p = 0
  · subst p
    rfl
  have he : Neighbor.step (view (source N p)) p fixed stride (L := L) =
      Neighbor.step (Forward.source N p).1 p fixed stride := by
    funext s x
    simp only [Neighbor.step,collect_eq N hp]
  unfold sweep
  rw [he]

end DyadicRank.Sieve.Pinned.Discovery.Growth
