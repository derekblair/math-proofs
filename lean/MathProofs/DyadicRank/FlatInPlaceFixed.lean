import MathProofs.DyadicRank.FlatInPlaceGuard

/-! A failed run stops at the first refusal. On success it has the
same state and probe cost as the extending run and uses no pushes. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {v : State} {t : Demand} {ops : List Op}

def fixed : State → List Op → (Bool × State) × ℕ
  | v, [] => ((true,v),0)
  | v, op::ops =>
    let r := attempt v op
    if r.1.1 then
      let u := fixed r.1.2 ops
      (u.1,r.2+u.2)
    else r

theorem Valid.fixed_eq (h : Valid v t) (ho : positive ops) :
    let u := drive v ops
    let f := fixed v ops
    (f.1.1 = true ↔ span u.1 ≤ v.data.size) ∧
      (f.1.1 = true → f.1.2 = u.1 ∧ f.2 = u.2.1) := by
  induction ops generalizing v t with
  | nil =>
    obtain ⟨_,g,_⟩ := h
    exact ⟨iff_of_true rfl g.space,fun _ => ⟨rfl,rfl⟩⟩
  | cons op ops ih =>
    obtain ⟨hx,hy,_⟩ := Online.split_step (t := t) ho
    obtain ⟨_,e,_,_,f,_⟩ := h.edit_spec op hx
    obtain ⟨ha,hb⟩ := h.attempt_eq op hx
    by_cases he : (attempt v op).1.1 = true
    · obtain ⟨hr,hp⟩ := hb he
      have hs := (f.fixed (ha.mp he)).size
      obtain ⟨hg,hu⟩ := ih e hy
      rw [hs] at hg
      simp only [fixed,ite_eq_left he,hr,hp,drive]
      exact ⟨hg,fun ht => ⟨(hu ht).1,congrArg ((edit v op).2.1 + ·) (hu ht).2⟩⟩
    · obtain ⟨_,hm,hc,_⟩ := e.run hy
      have hz : span (edit v op).1.2 ≤ span (drive (edit v op).1.2 ops).1 :=
        Online.span_mono ((le_max_left _ _).trans_eq hm.symm)
          ((le_max_left _ _).trans_eq hc.symm)
      simp only [fixed,ite_eq_right he,drive]
      exact ⟨iff_of_false he (fun hs => he (ha.mpr (hz.trans hs))),fun h' => (he h').elim⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
