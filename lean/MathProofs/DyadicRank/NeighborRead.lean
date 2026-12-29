import MathProofs.DyadicRank.NeighborBuild

/-! Both inner loops read their intervals forwards. The physical
order is already the reverse of the corresponding distinct list.
The touched vector also admits the zero-terminated reverse scan. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Arena (narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Route (Input)
open Linked
variable {n L : ℕ} {N : Input n} {a : Index n} {S : Type}

def read (a : Index n) (x : Fin n) (step : Fin n → S → S) (s : S) :=
  let v := bounds a.dir x
  ascend (fun i => a.data[i]?) (fun t y => step y t) v.2 v.1 s

theorem read_spec (h : Installed N a) (x : Fin n) (step : Fin n → S → S) (s : S) :
    read a x step s = (keys (prepare N).1 x).foldr step s := by
  have hx : Stores a.data (bounds a.dir x) (keep (N x)).reverse := h.rows x
  let v := bounds a.dir x
  have he := ascend_spec (fun i => a.data[i]?) (fun t y => step y t)
    v.2 v.1 s (keep (N x)).reverse hx.stop hx.segment.2
  rw [keys_keep]
  exact he.trans (reverse_fold step _ s)

def collect (a : Index n) (x : Fin n) (heads : Heads n) :=
  read a x (fun y r => read a y (fun z => Linked.visit x (y,z)) r) (start n heads)

theorem collect_eq (h : Installed N a) (x : Fin n) (heads : Heads n) :
    collect a x heads = gather (prepare N).1 x heads := by
  simp only [collect,read_spec h,gather,gatherKeys]

theorem collect_space (h : Installed N a) (x : Fin n) {heads : Heads n} (hh : Blank n heads) :
    let r := collect a x heads
    Fits r ∧ r.nodes.size ≤ min (arcs N) (walks N) ∧
      scratchBits n r.nodes.size r.live.size ≤ scratchLimit N := by
  rw [collect_eq h]
  exact gather_space N x hh

def release (p fixed stride : ℕ) (x : Fin n) (r : Bin n) (w : Packed.Builder n L) :=
  descend r.live (fun y s => flush p fixed stride x r.nodes s y)
    (narrow (cursorWidth n) r.live.size) (Sink.mk r.heads w)

theorem release_spec {r : Bin n} {u : Buckets n}
    (p fixed stride : ℕ) (x : Fin n) (hr : Represents r u) (hi : Indexed u)
    (w : Packed.Builder n L) :
    let z := release p fixed stride x r w
    Blank n z.heads ∧ z.out =
      (offer p x (images u) u.touched).foldl (Packed.appendJob fixed stride) w := by
  have hl := (ids_le hi.1).trans_lt (Packed.vertex_fit n)
  have he : (narrow (cursorWidth n) r.live.size).val = u.touched.length := by
    rw [hr.live_size,narrow_ok _ _ hl]
  have hz := descend_spec r.live (fun y s => flush p fixed stride x r.nodes s y)
    (narrow (cursorWidth n) r.live.size) (Sink.mk r.heads w) u.touched (hr.segment hi) he
  rw [release,hz]
  exact flush_fold p fixed stride x (Sink.mk r.heads w) (hr.pending hi) hi.1

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
