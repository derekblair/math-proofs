import MathProofs.DyadicRank.FlatOutput
import MathProofs.DyadicRank.FlatBound

/-! A fresh pool accepts the first graph call at handle zero.
Collapse all physical probes, including the intervening commands,
to a bound using just the allocation and the command count. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Route (Input)
variable {n m c : ℕ}

theorem first_page (hm : 0 < m) (hc : pageWidth n ≤ c) :
    let a := (boot m c).1
    a.gap = 0 ∧ a.Room (pageWidth n) := by
  let a := (boot m c).1
  obtain ⟨_,hu,hl,_⟩ := boot_spec m c
  have hg : a.gap = 0 := by
    by_contra hn
    exact (gap_spec a).2.2.1 0 (Nat.pos_of_ne_zero hn) (hl 0 hm)
  refine ⟨hg,?_,hg.trans_lt hm,?_⟩
  · unfold pageWidth
    omega
  · rw [hu,zero_add]
    exact hc

theorem extra_le {a s : Pool m c} (hr : a.Room (pageWidth n)) (hs : s.Fits) :
    a.claimCost n + readCost c a.gap (pageWidth n) + s.retireCost a.gap ≤
      setupFee n (universal n) + 3*editLimit m c := by
  have hi := cell_end (cursorWidth c) hr.2.1
  have hc := hr.2.2
  have hv := scan_le a
  have hp := insertCost_le hr
  have ht := retireCost_le hs hr.2.1
  unfold Pool.claimCost readCost
  unfold editLimit at hp ht ⊢
  omega

theorem history_le {a : Pool m c} (h : a.Fits) (hr : a.Room (pageWidth n)) (N : Input n)
    (p : ℕ) (ops : List Op) (hi : Op.drop a.gap ∉ ops) :
    let q := (claim a N p).1.2
    let s := run q ops
    a.claimCost n + readCost c a.gap (pageWidth n) + s.retireCost a.gap + probes q ops ≤
      setupFee n (universal n) + (ops.length+3)*editLimit m c := by
  obtain ⟨_,_,hf,_,_,_,_,he,_⟩ := claim_spec h hr N p
  have hs := (held hf he ops hi).1
  exact (Nat.add_le_add (extra_le hr hs) (probes_le hf ops)).trans_eq (by ring)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
