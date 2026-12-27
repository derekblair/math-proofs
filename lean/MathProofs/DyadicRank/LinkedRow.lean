import MathProofs.DyadicRank.LinkedGather
import MathProofs.DyadicRank.LinkedDrain
import MathProofs.DyadicRank.PackedRange

/-! The touched vector is consumed by the bounded reverse reader.
Upon return every entry of the original head table is reusable. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
open Packed
open Cache.Slots.Deferred (Segment cursorWidth)
open Arena (narrow narrow_ok)
variable {n L : ℕ} {r : Bin n} {u : Buckets n}

theorem Represents.pending (hr : Represents r u) (hi : Indexed u) :
    Pending r.nodes (images u) u.touched r.heads := by
  refine ⟨hr.width,fun y _ => ⟨hr.count y,hr.links y⟩,?_⟩
  intro y hy
  have he : images u y = [] := by
    by_contra hn
    exact hy ((hi.2 y).mpr hn)
  have hd := hr.count y
  have hc := hr.links y
  rw [he] at hd hc
  exact Prod.ext hd hc

theorem Represents.live_size (hr : Represents r u) : r.live.size = u.touched.length := by
  simpa using congrArg List.length hr.order

theorem ids_le {ys : List (Fin n)} (hd : ys.Nodup) : ys.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hd]
  simpa only [Fintype.card_fin] using Finset.card_le_univ ys.toFinset

theorem Represents.segment (hr : Represents r u) (hi : Indexed u) :
    Segment (cursorWidth n) r.live 0 u.touched.reverse := by
  constructor
  · rw [zero_add,List.length_reverse]
    exact (ids_le hi.1).trans_lt (vertex_fit n)
  · intro i _
    rw [zero_add,← hr.order]
    simp

def drain (p fixed stride : ℕ) (x : Fin n) (r : Bin n) (w : Builder n L) :=
  readBack (flush p fixed stride x r.nodes) r.live
    (narrow (cursorWidth n) 0) (narrow _ r.live.size) (Sink.mk r.heads w)

theorem drain_spec (p fixed stride : ℕ) (x : Fin n) (hr : Represents r u)
    (hi : Indexed u) (w : Builder n L) :
    let z := drain p fixed stride x r w
    Blank n z.1.heads ∧
      z.1.out = (offer p x (images u) u.touched).foldl (appendJob fixed stride) w ∧
      z.2 = rangeFee n (cursorWidth n) u.touched.length := by
  let g := cursorWidth n
  have hz := narrow_ok g 0 (by positivity)
  have hl : r.live.size < 2^g := hr.live_size.trans_lt ((ids_le hi.1).trans_lt (vertex_fit n))
  have he := readBack_spec (flush p fixed stride x r.nodes)
    (src := r.live) (lo := narrow g 0) (hi := narrow g r.live.size) (xs := u.touched.reverse)
    (by rw [hz]; exact hr.segment hi)
    (by rw [hz,narrow_ok _ _ hl,hr.live_size,zero_add,List.length_reverse]) (Sink.mk r.heads w)
  rw [List.reverse_reverse,List.length_reverse] at he
  obtain ⟨hb,ho⟩ := flush_fold p fixed stride x (Sink.mk r.heads w) (hr.pending hi) hi.1
  rw [drain,he]
  exact ⟨hb,ho,rfl⟩

end DyadicRank.Sieve.Pinned.Discovery.Linked
