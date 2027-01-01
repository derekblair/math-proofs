import MathProofs.DyadicRank.FlatInPlaceStep

/-! Each edit attains both new maxima. In particular the difference
in the returned array lengths accounts for every push. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {v : State} {t : Demand}

theorem initial_valid (b : Bank) : Valid ⟨0,0,b⟩ start := by
  have hf := (boot_spec 0 0).1
  refine ⟨(boot 0 0).1,⟨hf,⟨?_,?_⟩,⟨?_,?_⟩⟩,initial 0 0⟩
  · simp [hf.table]
  · intro i hi
    simp [hf.table] at hi
  · simp [hf.data,base]
  · intro i hi
    simp [hf.data] at hi

theorem Valid.edit_spec (h : Valid v t) (op : Op) (ho : positive [op]) :
    let r := edit v op
    let u := r.1.2
    r.1.1 = Online.wanted t op ∧ Valid u (t.next op) ∧
      u.slots = max v.slots (need t [op]).1 ∧ u.bits = max v.bits (need t [op]).2 ∧
      Extent (span u) v.data u.data ∧ r.2.1 ≤ rate u.slots u.bits ∧
      r.2.2 = span u-v.data.size := by
  obtain ⟨m,c,b⟩ := v
  change ∃ a : Pool m c, Image 0 a b ∧ Matches a t at h
  obtain ⟨a,f,g⟩ := h
  cases op with
  | drop i =>
    obtain ⟨_,hp,e⟩ := f.retire_eq i
    have hl := hp.trans_le (retire_le f.fits i)
    have hk : Extent (stop 0 m c) b (retire 0 m c b i).1.2 :=
      ⟨e.frame.size.trans (max_eq_left f.space).symm,fun j hj _ => e.frame.same j (Or.inr hj)⟩
    simp only [edit,Online.wanted,need,Nat.max_zero]
    exact ⟨trivial,⟨_,e.image,g.drop i⟩,trivial,trivial,hk,hl.trans (Nat.le_add_left _ _),
      (Nat.sub_eq_zero_of_le f.space).symm⟩
  | put w x =>
    have hm := le_max_left m (t.gap+1)
    have hc := le_max_left c (t.used+w)
    obtain ⟨hi,hp,hk,q,e,l,_⟩ := write_spec f g hm hc (Nat.lt_of_succ_le (le_max_right _ _)) (le_max_right _ _) ho.1 x
    have hs : a.scanCost ≤ 2*stop 0 m c := (scan_le a).trans (by unfold stop base; omega)
    have hz := Online.span_mono hm hc
    simp only [edit,issue,Online.wanted,survey_eq f g,need,Nat.max_zero]
    refine ⟨hi,⟨q,e,l⟩,rfl,rfl,hk,(Nat.add_le_add hs hp).trans ?_,rfl⟩
    change 2*stop 0 m c+_ ≤ rate (max m (t.gap+1)) (max c (t.used+w))
    unfold rate
    omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
