import MathProofs.DyadicRank.MomentShoreReports

/-! Restricting a placement preserves the inherited tests. Its
outgoing reports allow the other shore to check each crossing arc. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable {v : V} {N : V → List V} {E : I → I → Prop} {A B C : Finset I}
variable {M : I → V → Prop} {s t : Finset V} {f : I → V} {u : I → Finset V}

theorem sites (h : Fits v N E (s ∪ t) A M f) (hb : side A s f = B) :
    (∀ i ∈ B, f i ∈ s) ∧ (∀ i ∈ A \ B, f i ∈ t) := by
  subst B
  refine ⟨fun _ hi => (mem_filter.mp hi).2,?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  exact (mem_union.mp (h.site i ha)).resolve_left (fun e => hb (mem_filter.mpr ⟨ha,e⟩))

theorem tint_iff {i : I} (hi : i ∈ C) {x y : V} (hy : y ∈ t) :
    y ∈ tint N t C x ↔ y ∈ N x := by
  have hc : C ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,hi⟩
  simp [tint,hc,hy]

theorem Fits.restrict (h : Fits v N E (s ∪ t) A M f) (hb : B ⊆ A) (hc : C ⊆ A)
    (hs : ∀ i ∈ B, f i ∈ s)
    (hl : ∀ i ∈ B, tint N t C (f i) = u i) (hr : ∀ i ∈ C, tint N s B (f i) = u i) :
    Fits v N E s B (child N E M t C u) (trim v B f) := by
  refine ⟨fun _ hi => ite_eq_right hi,?_,?_,?_,?_⟩
  · intro i hi
    rw [trim,ite_eq_left hi]
    exact hs i hi
  · intro i hi
    rw [trim,ite_eq_left hi]
    refine ⟨h.test i (hb hi),hl i hi,?_⟩
    intro j hj he
    rw [← hr j hj]
    exact (tint_iff hi (hs i hi)).mpr (h.arc j (hc hj) i (hb hi) he)
  · intro i hi j hj
    simp only [trim,ite_eq_left hi,ite_eq_left hj]
    exact h.unique i (hb hi) j (hb hj)
  · intro i hi j hj he
    simp only [trim,ite_eq_left hi,ite_eq_left hj]
    exact h.arc i (hb hi) j (hb hj) he

theorem cut_pair (h : Fits v N E (s ∪ t) A M f) (hb : side A s f = B)
    (hu : report N s t B (A \ B) f = u) :
    Fits v N E s B (child N E M t (A \ B) u) (trim v B f) ∧
    Fits v N E t (A \ B) (child N E M s B u) (trim v (A \ B) f) := by
  have he : B ⊆ A := hb ▸ (show side A s f ⊆ A from filter_subset _ _)
  obtain ⟨hs,ht⟩ := sites h hb
  have hl (i : I) (hi : i ∈ B) : tint N t (A \ B) (f i) = u i := by
    rw [← hu,report,ite_eq_left hi]
  have hr (i : I) (hi : i ∈ A \ B) : tint N s B (f i) = u i := by
    rw [← hu,report,ite_eq_right (mem_sdiff.mp hi).2,ite_eq_left hi]
  have hg : Fits v N E (t ∪ s) A M f := by rw [union_comm]; exact h
  exact ⟨h.restrict he sdiff_subset hs hl hr,hg.restrict sdiff_subset he ht hr hl⟩

end DyadicRank.MomentShore
