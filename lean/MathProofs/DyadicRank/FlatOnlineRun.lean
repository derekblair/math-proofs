import MathProofs.DyadicRank.FlatOnlineStep

/-! Only positive widths are admitted in the online interface.
After any prefix, both capacities attain the minima of the reference
history for that prefix. Releases never reduce a capacity. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {v : State} {t : Demand} {op : Op} {ops : List Op}

def drive : State → List Op → State × ℕ × ℕ
  | v, [] => (v,0,v.data.size)
  | v, op::ops =>
    let r := edit v op
    let u := drive r.1.2 ops
    (u.1,r.2.1+u.2.1,max r.2.2 u.2.2)

theorem split_step (h : positive (op::ops)) :
    positive [op] ∧ positive ops ∧
    (need t (op::ops)).1 = max (need t [op]).1 (need (t.next op) ops).1 ∧
    (need t (op::ops)).2 = max (need t [op]).2 (need (t.next op) ops).2 := by
  cases op <;> simp [positive,need] at h ⊢ <;> exact h

theorem Valid.run (h : Valid v t) (ho : positive ops) :
    let u := (drive v ops).1
    Valid u (ops.foldl Demand.next t) ∧
      u.slots = max v.slots (need t ops).1 ∧ u.bits = max v.bits (need t ops).2 := by
  induction ops generalizing v t with
  | nil => exact ⟨h,(Nat.max_zero _).symm,(Nat.max_zero _).symm⟩
  | cons op ops ih =>
    obtain ⟨hx,hs,hm,hc⟩ := split_step (t := t) ho
    obtain ⟨a,g⟩ := h
    obtain ⟨_,e,hl,hd,_⟩ := g.edit_spec op hx
    obtain ⟨hu,hj,hz⟩ := ih e hs
    simp only [drive,List.foldl_cons,hm,hc]
    exact ⟨hu,hj.trans (by rw [hl,max_assoc]),hz.trans (by rw [hd,max_assoc])⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
