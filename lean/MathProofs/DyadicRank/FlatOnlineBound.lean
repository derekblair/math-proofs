import MathProofs.DyadicRank.FlatOnlinePrice

/-! During a move include the old bank and the peak of replacement
construction. These arrays can be retired at the end of each command. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {v : State} {t : Demand} {ops : List Op}

theorem Valid.cost (h : Valid v t) (ho : positive ops) (M C : ℕ)
    (hm : v.slots ≤ M) (hc : v.bits ≤ C) (hs : (need t ops).1 ≤ M) (hd : (need t ops).2 ≤ C) :
    let u := drive v ops
    u.2.1 ≤ ops.length*charge M C M C ∧ u.2.2 ≤ 5*stop 0 M C := by
  induction ops generalizing v t with
  | nil =>
    obtain ⟨_,g⟩ := h
    have hl := g.bound.trans (Nat.mul_le_mul_left 2 (span_mono hm hc))
    exact ⟨Nat.zero_le _,hl.trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 5))⟩
  | cons op ops ih =>
    obtain ⟨hx,hy,he,hf⟩ := split_step (t := t) ho
    rw [he] at hs
    rw [hf] at hd
    obtain ⟨a,g⟩ := h
    obtain ⟨_,e,hl,hw,hp,hk⟩ := g.edit_spec op hx
    have hj := hl.trans_le (max_le hm (max_le_iff.mp hs).1)
    have hz := hw.trans_le (max_le hc (max_le_iff.mp hd).1)
    obtain ⟨ht,hu⟩ := ih e hy hj hz (max_le_iff.mp hs).2 (max_le_iff.mp hd).2
    have hb := hp.trans (charge_le hm hc hj hz)
    have hq := hk.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (span_mono hm hc))
      (Nat.mul_le_mul_left 3 (span_mono hj hz)))
    simp only [drive,List.length_cons,Nat.succ_mul ops.length]
    exact ⟨(Nat.add_le_add hb ht).trans_eq (Nat.add_comm _ _),max_le (hq.trans (by omega)) hu⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
