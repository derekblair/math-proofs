import MathProofs.DyadicRank.MomentShoreTrim

/-! Two accepted child placements use disjoint vertex sets. In
particular a joined placement has no additional collision terms. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable {v : V} {N : V → List V} {E : I → I → Prop} {A B C : Finset I}
variable {M : I → V → Prop} {s t : Finset V} {f g : I → V} {u : I → Finset V}

theorem cross (hl : Fits v N E s B (child N E M t C u) f)
    (hr : Fits v N E t C (child N E M s B u) g)
    {i j : I} (hi : i ∈ B) (hj : j ∈ C) (he : E i j) : g j ∈ N (f i) := by
  have hx := (hr.test j hj).2.2 i hi he
  rw [← (hl.test i hi).2.1] at hx
  exact (tint_iff hj (hr.site j hj)).mp hx

theorem splice_fits (hd : Disjoint s t) (hb : B ⊆ A)
    (hl : Fits v N E s B (child N E M t (A \ B) u) f)
    (hr : Fits v N E t (A \ B) (child N E M s B u) g) :
    Fits v N E (s ∪ t) A M (splice B f g) := by
  have hn (i : I) (hi : i ∈ A) (h : i ∉ B) : i ∈ A \ B := mem_sdiff.mpr ⟨hi,h⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [splice,ite_eq_right (show i ∉ B from fun e => hi (hb e))]
    exact hr.idle i (fun e => hi (mem_sdiff.mp e).1)
  · intro i hi
    unfold splice
    split
    next h => exact mem_union_left _ (hl.site i h)
    next h => exact mem_union_right _ (hr.site i (hn i hi h))
  · intro i hi
    unfold splice
    split
    next h => exact (hl.test i h).1
    next h => exact (hr.test i (hn i hi h)).1
  · intro i hi j hj he
    by_cases hx : i ∈ B <;> by_cases hy : j ∈ B <;>
      simp only [splice,hx,hy,ite_true,ite_false] at he
    · exact hl.unique i hx j hy he
    · exact (disjoint_left.mp hd (hl.site i hx) (he.symm ▸ hr.site j (hn j hj hy))).elim
    · exact (disjoint_left.mp hd (hl.site j hy) (he ▸ hr.site i (hn i hi hx))).elim
    · exact hr.unique i (hn i hi hx) j (hn j hj hy) he
  · intro i hi j hj he
    by_cases hx : i ∈ B <;> by_cases hy : j ∈ B <;>
      simp only [splice,hx,hy,ite_true,ite_false]
    · exact hl.arc i hx j hy he
    · exact cross hl hr hx (hn j hj hy) he
    · exact cross hr hl (hn i hi hx) hy he
    · exact hr.arc i (hn i hi hx) j (hn j hj hy) he

theorem splice_side (hd : Disjoint s t) (hb : B ⊆ A)
    (hl : Fits v N E s B (child N E M t (A \ B) u) f)
    (hr : Fits v N E t (A \ B) (child N E M s B u) g) :
    side A s (splice B f g) = B := by
  ext i
  rw [side,mem_filter,splice]
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi]
    exact iff_of_true ⟨hb hi,hl.site i hi⟩ hi
  · rw [ite_eq_right hi]
    exact ⟨fun h => (disjoint_left.mp hd h.2 (hr.site i (mem_sdiff.mpr ⟨h.1,hi⟩))).elim,
      fun h => (hi h).elim⟩

theorem splice_report [Fintype I] (hu : u ∈ slates N s t B C)
    (hl : Fits v N E s B (child N E M t C u) f)
    (hr : Fits v N E t C (child N E M s B u) g) :
    report N s t B C (splice B f g) = u := by
  funext i
  by_cases hi : i ∈ B
  · rw [report,ite_eq_left hi,splice,ite_eq_left hi]
    exact (hl.test i hi).2.1
  · rw [report,ite_eq_right hi]
    by_cases hj : i ∈ C
    · rw [ite_eq_left hj,splice,ite_eq_right hi]
      exact (hr.test i hj).2.1
    · rw [ite_eq_right hj]
      exact (inactive hu (fun h => (mem_union.mp h).elim hi hj)).symm

end DyadicRank.MomentShore
