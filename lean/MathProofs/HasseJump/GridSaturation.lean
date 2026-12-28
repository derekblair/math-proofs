import MathProofs.HasseJump.GridScore

/-! # Full score leaves no room for a free pair

At the hard threshold every feasible selection already contains *all*
the bumps in any extension realizing it. This also handles zero penalties.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth SignedDecisions

variable {V B X : Type} [Fintype V] [DecidableEq V]
  {b : V → B} {v : V → X} {up : V → Bool} {F : B → B → Prop}
  {R : V → V → Prop} [DecidableRel R] [IsStrictOrder V R]
  {w : V × V → ℤ} {good : B → X → X → Prop}
  (h : Wiring b v up F R) (hw : Rewards b v up w good)
  (rank : ∃ f : B → ℕ, ∀ i j, F i j → f i < f j)
  {S T : Selection V} {l r : B → X}

include h hw rank

theorem saturated (ok : Feasible (coversB R) S) (save : Records b v w S l r)
    (valid : Feasible (coversB R) T) (sub : ∀ a c, S a c = true → T a c = true)
    (a c : V) (hit : T a c = true) : (a,c) ∈ paid w S := by
  obtain ⟨lo,hi,path⟩ := (h a c).mp ((coversB_eq_true R).mp (valid.1 a c hit))
  obtain ⟨d,e,m,da,dl,_⟩ := save (b a)
  obtain ⟨de,ld,he,be,_⟩ := (paid_iff hw).mp m
  have ae := (h a e).mpr ⟨lo,he,.inl (da.symm.trans be)⟩
  have left (dc : Covers R d c) : (a,c) ∈ paid w S := by
    obtain ⟨x,y⟩ := rectangle valid hit (sub d e de) ae dc
    rw [x,y]
    exact m
  rcases path with eq | f | ⟨back,ne⟩
  · exact left ((h d c).mpr ⟨ld,hi,.inl (da.trans eq)⟩)
  · exact left ((h d c).mpr ⟨ld,hi,.inr (.inl (by rw [da]; exact f))⟩)
  by_cases bad : v d ≠ v c
  · exact left ((h d c).mpr ⟨ld,hi,.inr (.inr ⟨by rw [da]; exact back,bad⟩)⟩)
  obtain ⟨f,g,n,fc,_,gr⟩ := save (b c)
  obtain ⟨fg,lf,hg,bg,_⟩ := (paid_iff hw).mp n
  have matchVal : v d = v g := dl.trans
    (((recorded_values h hw rank ok save).2 _ _ back).trans gr.symm)
  have diff : v a ≠ v g := fun eq => ne
    (eq.trans (matchVal.symm.trans (not_not.mp bad)))
  have ag := (h a g).mpr ⟨lo,hg,.inr (.inr ⟨by rw [← bg,fc]; exact back,diff⟩)⟩
  have fc' := (h f c).mpr ⟨lf,hi,.inl fc⟩
  obtain ⟨x,y⟩ := rectangle valid hit (sub f g fg) ag fc'
  rw [x,y]
  exact n

theorem all_paid (ok : Feasible (coversB R) S) (save : Records b v w S l r)
    (a c : V) (hit : S a c = true) : (a,c) ∈ paid w S :=
  saturated h hw rank ok save ok (fun _ _ e => e) a c hit

theorem exact_bumps [Fintype B] [DecidableEq B] (ok : Feasible (coversB R) S)
    (full : (Fintype.card B : ℤ) ≤ score w S)
    {u : List V} (m : u ∈ exts R Finset.univ)
    (sub : ∀ a c, S a c = true → selOf R (posUnder u) a c = true) :
    selOf R (posUnder u) = S := by
  obtain ⟨l,r,_,save⟩ := decode_quota h hw rank ok full
  have valid : Feasible (coversB R) (selOf R (posUnder u)) :=
    feasible_iff_realized.mpr ⟨u,m,fun _ _ e => e⟩
  funext a c
  exact Bool.eq_iff_iff.mpr ⟨fun e =>
    ((paid_iff hw).mp (saturated h hw rank ok save valid sub a c e)).1,sub a c⟩

end HasseJump.Clique.Grid
