import MathProofs.DyadicRank.DestinationBuffer

/-! The live write and cursor advance already belong to the
packing charge. Account separately for growth at either port. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Cache.Slots (transfer)
open Cache.Slots.Deferred (before_spec cursorWidth)
open Growth (blockFee)
variable {α : Type} {D : ℕ} {w : Buffer α D} {xs : List α}

def charge (P : ℕ) (w : Buffer α D) :=
  blockFee D P w.pos.val w.block.meter

def relocationFee (D P c : ℕ) :=
  let T := transfer D P
  (2*D+3) + c*(2*T+D+1) + (c+c+1)*T

private theorem replace_fee (P : ℕ) (h : Stores w xs) (x : α)
    (hf : xs.length+1 < 2^D) (he : xs.length = w.block.cap.val) :
    blockFee D P (xs.length+1) (Growth.replace w.block x).meter =
      blockFee D P xs.length w.block.meter + (D+1) + relocationFee D P xs.length := by
  obtain ⟨a,ha,_⟩ := h.contents
  have hv := Growth.enlarge_spec w.block.cap ha.stats (by rw [← he]; exact hf)
  let dst := Array.replicate (Growth.enlarge w.block.cap).val x
  have hd : dst.size = (Growth.enlarge w.block.cap).val := by simp [dst]
  have hm := (Growth.relocate_spec w.block.data w.block.cap.val w.block.cap dst
    w.block.meter.copies rfl ha.size.ge (by rw [hd,hv]; omega)).2.1
  change blockFee D P (xs.length+1) (Growth.record w.block.meter w.block.cap.val
    (Growth.enlarge w.block.cap).val
    (Growth.relocate w.block.data w.block.cap dst w.block.meter.copies).2) = _
  rw [hm,hv,he]
  simp only [blockFee,Growth.record,relocationFee]
  ring

theorem Stores.put_charge (h : Stores w xs) (P : ℕ) (x : α) (hf : xs.length+1 < 2^D) :
    charge P (Destination.put w x) = charge P w + (D+1) +
      if w.pos.val < w.block.cap.val then 0 else relocationFee D P w.pos.val := by
  have hp := (h.put x hf).cursor
  rw [List.length_append,List.length_cons,List.length_nil] at hp
  rw [charge,hp,charge]
  change blockFee D P (xs.length+1) (Growth.reserve w.block w.pos x).meter = _
  simp only [Growth.reserve,before_spec,decide_eq_true_eq,h.cursor]
  split
  · simp only [blockFee]
    ring
  · rename_i hn
    obtain ⟨a,ha,he⟩ := h.contents
    have hs : a.size = xs.length := by simpa using congrArg List.length he
    exact replace_fee P h x hf (le_antisymm (hs.symm.trans_le ha.live) (le_of_not_gt hn))

theorem Stores.balance (h : Stores w xs) (P : ℕ) :
    charge P w + (2*D+3*P+1)*cursorWidth xs.length =
      (D+1)*xs.length + (5*D+4*P+5)*Growth.capacity xs.length := by
  obtain ⟨hc,hm,he,_,_⟩ := h.totals
  have hb := Growth.block_balance D P xs.length _ _ he
  have hr : w.block.meter.requests = cursorWidth xs.length := congrArg Growth.Meter.requests hm
  rw [hr,hc] at hb
  rw [charge,h.cursor]
  exact hb

theorem Stores.charge_le (h : Stores w xs) (P : ℕ) :
    charge P w ≤ (11*D+8*P+11)*xs.length := by
  obtain ⟨hc,_,_,hu,_⟩ := h.totals
  rw [hc] at hu
  refine (Nat.le_add_right _ _).trans ((h.balance P).trans_le ?_)
  calc
    _ ≤ (D+1)*xs.length + (5*D+4*P+5)*(2*xs.length) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
    _ = _ := by ring

end DyadicRank.Sieve.Pinned.Discovery.Destination
