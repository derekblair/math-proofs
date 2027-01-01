import MathProofs.DyadicRank.FlatInPlacePort

/-! A single fixed-port step stays inside the array even on a
miss. Its ordinary probes are at most seven times the port size. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {v : State} {t : Demand}

theorem Valid.next_slots (h : Valid v t) (op : Op) :
    (edit v op).1.2.slots ≤ v.slots+1 := by
  cases op with
  | drop => exact Nat.le_succ _
  | put w x =>
    obtain ⟨m,c,b⟩ := v
    obtain ⟨a,f,g⟩ := h
    simp only [edit,issue,survey_eq f g]
    exact max_le (Nat.le_succ m) (Nat.succ_le_succ (g.gap.trans_le (gap_spec a).1))

theorem Valid.attempt_bound (h : Valid v t) (op : Op) (ho : positive [op]) :
    let f := attempt v op
    f.2 ≤ 7*v.data.size ∧
      (f.1.1 = true → Valid f.1.2 (t.next op) ∧ f.1.2.data.size = v.data.size ∧
        f.1.2.slots ≤ v.slots+1) := by
  obtain ⟨ha,hb⟩ := h.attempt_eq op ho
  by_cases he : (attempt v op).1.1 = true
  · obtain ⟨_,e,_,_,f,hp,_⟩ := h.edit_spec op ho
    obtain ⟨hr,hq⟩ := hb he
    have hz := ha.mp he
    have hs := (f.fixed hz).size
    refine ⟨hq.trans_le (hp.trans ?_),fun _ => ?_⟩
    · unfold span stop base at hz
      unfold rate editLimit stop base
      omega
    · rw [hr]
      exact ⟨e,hs,h.next_slots op⟩
  refine ⟨?_,fun e => (he e).elim⟩
  cases op with
  | drop => exact (he rfl).elim
  | put w x =>
    obtain ⟨m,c,b⟩ := v
    change ∃ a : Pool m c, Image 0 a b ∧ Matches a t at h
    obtain ⟨a,f,g⟩ := h
    have hl := scan_le a
    have hs := f.space
    unfold stop base at hs
    simp only [attempt,survey_eq f g] at he ⊢
    by_cases hn : 0 < w ∧ stop 0 (max m (t.gap+1)) (max c (t.used+w)) ≤ b.size
    · rw [ite_eq_left hn] at he
      exact (he rfl).elim
    · rw [ite_eq_right hn]
      change a.scanCost ≤ 7*b.size
      omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
