import MathProofs.DyadicRank.DestinationWriter

/-! Compare an arbitrary job boundary or partial image chain with
the final blocks, including both sides of the latest relocation. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Packed (contents high directory_length)
open Growth (capacity)
open Route (Input)
variable {α : Type} {D n p : ℕ} {N : Input n} {w : Writer n}

theorem Stores.mono {u v : Buffer α D} {xs ys : List α}
    (hu : Stores u xs) (hv : Stores v ys) (hl : xs.length ≤ ys.length) :
    u.block.data.size ≤ v.block.data.size ∧ u.block.meter.peak ≤ v.block.meter.peak := by
  obtain ⟨ha,_,he,_,_⟩ := hu.totals
  obtain ⟨hb,_,hf,_,_⟩ := hv.totals
  have hc : capacity xs.length ≤ capacity ys.length :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.clog_mono_right 2 (Nat.succ_le_succ hl))) 1
  rw [he.overlap,hf.overlap,ha,hb]
  omega

theorem split_lengths (us vs : List (Job n)) :
    (contents (us ++ vs)).length = (contents us).length + (contents vs).length ∧
      high 0 1 (us ++ vs) = max (high 0 1 us) (high 0 1 vs) := by
  induction us with
  | nil => simp [contents,high]
  | cons j us ih =>
    constructor
    · simp only [List.cons_append,contents,List.length_append,ih.1,Nat.add_assoc]
    · simp only [List.cons_append,high,ih.2,max_assoc]

theorem prefix_written {us vs : List (Job n)} (h : Covers N p (us ++ vs)) :
    Written (us.foldl emit (start n)) us := by
  obtain ⟨he,hu⟩ := Packed.lengths_fit N p
  have ht := Forward.high_fit h
  rw [← h.count,List.length_append] at he
  rw [← Packed.contents_eq h,(split_lengths us vs).1] at hu
  rw [(split_lengths us vs).2] at ht
  obtain ⟨ha,hb,hv⟩ := write_spec us (start n) [] [] (empty_stores _ _) (empty_stores _ _)
    (by rw [List.length_nil,zero_add]; omega) (by rw [List.length_nil,zero_add]; omega) (by omega)
  have hz : (start n).peak.val = 0 := Arena.narrow_ok _ _ (by positivity)
  exact ⟨ha,hb,hv.trans (by rw [hz,max_eq_right (Nat.zero_le _)])⟩

theorem header_prefix {us vs : List (Job n)} (h : Covers N p (us ++ vs))
    (hw : Written w (us ++ vs)) :
    let z := us.foldl emit (start n)
    z.heads.block.meter.peak ≤ w.heads.block.meter.peak ∧
      z.data.block.data.size ≤ w.data.block.data.size := by
  have hz := prefix_written h
  exact ⟨(hz.heads.mono hw.heads
    (by rw [directory_length,directory_length,List.length_append]; omega)).2,
    (hz.data.mono hw.data (by rw [(split_lengths us vs).1]; omega)).1⟩

theorem image_prefix {us vs : List (Job n)} {j : Job n}
    (h : Covers N p (us ++ j::vs)) (hw : Written w (us ++ j::vs))
    (xs ys : List (Fin n)) (hj : j.2 = xs ++ ys) :
    let z := us.foldl emit (start n)
    let r := xs.foldl accept (beginRow z.data)
    z.heads.block.data.size ≤ w.heads.block.data.size ∧
      r.data.block.meter.peak ≤ w.data.block.meter.peak := by
  have hz := prefix_written h
  have hd := (Packed.lengths_fit N p).2
  have ht := Forward.high_fit h
  obtain ⟨hc,hk⟩ := split_lengths us (j::vs)
  rw [contents,List.length_append,hj,List.length_append] at hc
  rw [← Packed.contents_eq h,hc] at hd
  have hj' : high 0 1 (j::vs) = max (0+1*j.2.length+1) (high 0 1 vs) := rfl
  rw [hk,hj',zero_add,one_mul,hj,List.length_append] at ht
  have hr := (row_spec hz.data xs (by omega) (by omega)).1
  exact ⟨(hz.heads.mono hw.heads
    (by rw [directory_length,directory_length,List.length_append]; omega)).1,
    (hr.mono hw.data (by rw [List.length_append,hc]; omega)).2⟩

end DyadicRank.Sieve.Pinned.Discovery.Destination
