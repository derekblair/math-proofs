import MathProofs.DyadicRank.ScratchGather

/-! A chain in the compact execution visits only newly written
slots. The touched scan also stops at the live cursor. No copy or
clearing of either scratch array is required between sources. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Linked (Node Nodes Chain Pending Sink flush flush_out)
open Packed (headWidth Builder)
variable {n L : ℕ} {a : Nodes n} {c : Word (headWidth n)}

theorem chain_prefix {w : Buffer (Node n) (headWidth n)} (h : Tracks w a c)
    {i : ℕ} {xs : List (Fin n)} (hc : Chain a i xs) : Chain w.data i xs := by
  induction xs generalizing i with
  | nil => exact hc
  | cons x xs ih =>
    rw [Chain] at hc ⊢
    obtain ⟨hi,j,hj,ht⟩ := hc
    refine ⟨hi.trans_le (h.fits.trans_eq h.size.symm),j,?_,ih ht⟩
    rw [Linked.nodeAt,h.read i hi]
    exact hj

theorem Models.pending {r : Row n} {u : Linked.Bin n} {v : Buckets n}
    (h : Models r u c) (hr : Linked.Represents u v) (hi : Indexed v) :
    Pending r.nodes.data (images v) v.touched u.heads := by
  have hp := hr.pending hi
  refine ⟨hp.width,?_,hp.clear⟩
  intro y hy
  obtain ⟨hv,hc⟩ := hp.ready y hy
  exact ⟨hv,chain_prefix h.nodes hc⟩

private theorem flush_eq {f : Fin n → List (Fin n)} {ys : List (Fin n)} {a' : Nodes n}
    (p fixed stride : ℕ) (x : Fin n) (s : Sink n L) (ha : Pending a f ys s.heads)
    (hb : Pending a' f ys s.heads) (hn : ys.Nodup) :
    ys.foldl (flush p fixed stride x a) s = ys.foldl (flush p fixed stride x a') s := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp hn
    have he : flush p fixed stride x a s y = flush p fixed stride x a' s y := by
      have ho := (flush_out (s := s) p fixed stride x ha).trans
        (flush_out (s := s) p fixed stride x hb).symm
      exact congrArg (Sink.mk (s.heads.setIfInBounds y.val (Linked.cell n 0 0))) ho
    rw [List.foldl_cons,List.foldl_cons,he]
    exact ih (flush p fixed stride x a' s y) (ha.next hy) (hb.next hy) ht

def release (p fixed stride : ℕ) (x : Fin n) (r : Row n) (w : Builder n L) :=
  Neighbor.descend r.live.data (fun y s => flush p fixed stride x r.nodes.data s y)
    r.live.pos (Sink.mk r.heads w)

theorem release_eq {r : Row n} {u : Linked.Bin n} {v : Buckets n}
    (p fixed stride : ℕ) (x : Fin n) (w : Builder n L)
    (h : Models r u c) (hr : Linked.Represents u v) (hi : Indexed v) :
    release p fixed stride x r w = Neighbor.release p fixed stride x u w := by
  have hs := h.live.segment
  rw [hr.order] at hs
  have he := h.live.cursor.trans hr.live_size
  have hl := (Linked.ids_le hi.1).trans_lt (Packed.vertex_fit n)
  have hd : (narrow (cursorWidth n) u.live.size).val = v.touched.length := by
    rw [hr.live_size,narrow_ok _ _ hl]
  have hp := hr.pending hi
  have hq := h.pending hr hi
  rw [release,h.heads,Neighbor.release,
    Neighbor.descend_spec _ _ _ _ v.touched hs he,
    Neighbor.descend_spec _ _ _ _ v.touched (hr.segment hi) hd]
  exact flush_eq p fixed stride x (Sink.mk u.heads w) hq hp hi.1

end DyadicRank.Sieve.Pinned.Discovery.Scratch
