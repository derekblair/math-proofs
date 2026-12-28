import MathProofs.DyadicRank.FlatInPlaceEdit

/-! Monotone extents compose over any finite history. Pushes
telescope exactly, including prefixes served entirely by old bits. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {v : State} {t : Demand} {ops : List Op}

def drive : State → List Op → State × ℕ × ℕ
  | v, [] => (v,0,0)
  | v, op::ops =>
    let r := edit v op
    let u := drive r.1.2 ops
    (u.1,r.2.1+u.2.1,r.2.2+u.2.2)

theorem Valid.run (h : Valid v t) (ho : positive ops) :
    let u := (drive v ops).1
    Valid u (ops.foldl Demand.next t) ∧ u.slots = max v.slots (need t ops).1 ∧
      u.bits = max v.bits (need t ops).2 ∧ Extent (span u) v.data u.data ∧
      (drive v ops).2.2 = span u-v.data.size ∧
      (drive v ops).2.1 ≤ ops.length*rate u.slots u.bits := by
  induction ops generalizing v t with
  | nil =>
    have hs : span v ≤ v.data.size := by
      obtain ⟨_,f,_⟩ := h
      exact f.space
    exact ⟨h,(Nat.max_zero _).symm,(Nat.max_zero _).symm,
      ⟨(max_eq_left hs).symm,fun _ _ _ => rfl⟩,(Nat.sub_eq_zero_of_le hs).symm,Nat.zero_le _⟩
  | cons op ops ih =>
    obtain ⟨hx,hy,he,hf⟩ := Online.split_step (t := t) ho
    obtain ⟨_,e,hl,hd,f,hp,hk⟩ := h.edit_spec op hx
    obtain ⟨g,hm,hc,j,hu,hq⟩ := ih e hy
    have ha := (le_max_left _ _).trans_eq hm.symm
    have hb := (le_max_left _ _).trans_eq hc.symm
    have hz : span (edit v op).1.2 ≤ span (drive (edit v op).1.2 ops).1 :=
      Online.span_mono ha hb
    have hs := f.size
    simp only [drive,List.foldl_cons,he,hf,List.length_cons,Nat.succ_mul]
    refine ⟨g,hm.trans (by rw [hl,max_assoc]),hc.trans (by rw [hd,max_assoc]),f.trans j hz,
      ?_,(Nat.add_le_add (hp.trans (rate_mono ha hb)) hq).trans_eq (Nat.add_comm _ _)⟩
    rw [hk,hu]
    omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
