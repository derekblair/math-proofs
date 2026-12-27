import MathProofs.DyadicRank.ForwardLoad

/-! Empty discovery implies termwise zero, even for signed weights.
No prime table or template is involved in this implication. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Forward
open Finset
open Route (Input)
open Packed (imageCount)
variable {n p : ℕ} {N : Input n}

theorem empty_iff (N : Input n) (p : ℕ) :
    (load N p).1.peak.val = 0 ↔ (eligible N p).card = 0 := by
  rw [(loaded N p).2.1,high_zero,← (covers N p).count,List.length_eq_zero_iff]

theorem empty_images (h : (eligible N p).card = 0) : imageCount N p = 0 := by
  simp [imageCount,card_eq_zero.mp h]

theorem empty_entry (h : (eligible N p).card = 0) (w : Rows n p) (s : Role p) (a : Fin n) :
    entry N w s a = 0 := by
  unfold entry
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun f _ => ?_
  split
  · unfold summand
    split
    · rename_i hxy
      split
      · rename_i hf
        have hi : ∀ i, f i ∈ allowed N x y := fun i => (mem_allowed N x y _).mpr (hf.2 i)
        have ht : (x,y) ∈ eligible N p :=
          mem_filter.mpr ⟨mem_univ _,hxy,enough_images hf.1 hi⟩
        rw [card_eq_zero.mp h] at ht
        exact (notMem_empty _ ht).elim
      · rfl
    · rfl
  · rfl

theorem empty_load (h : (eligible N p).card = 0) :
    (load N p).1.table.headers.size = 0 ∧ (load N p).1.table.images.size = 0 ∧
    (load N p).1.fee = 1 := by
  obtain ⟨ha,_,hc,_⟩ := loaded N p
  have hu := empty_images h
  refine ⟨ha.jobs.trans ((covers N p).count.trans h),
    ha.used.trans ((Packed.contents_eq (covers N p)).trans hu),?_⟩
  simpa only [h,hu,Packed.packCost,zero_mul,add_zero] using hc

end DyadicRank.Sieve.Pinned.Discovery.Forward
