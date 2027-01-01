import MathProofs.HasseJump.BagSplit
import MathProofs.HasseJump.BagTape

/-! # A binary tree with one fork per vertex at the original width

Use a forest order witnessing the requested width. A recursive call
with no interior vertices returns its boundary as a leaf. Each fork
removes a single interior vertex and passes its frontier to the left.
This construction is existential.
-/

namespace HasseJump.Frontier.Exact
open Finset

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} {t : ℕ}

private theorem buildZone [DecidableRel G] {r : V → V → Bool}
    (h : Frontier.Valid G r t) (fuel : ℕ) (S B : Finset V)
    (z : Zone G r t S B) (bound : S.card < fuel) :
    ∃ s : Schedule V, Regions G s (S ∪ B) ∧ s.Fits (t+1) S.card ∧ s.root = B.toList := by
  induction fuel generalizing S B with
  | zero => omega
  | succ fuel ih =>
    have small : B.toList.length ≤ t+1 := by rw [length_toList]; exact z.small
    have setB : B.toList.toFinset = B := by rw [toList_toFinset]
    rcases S.eq_empty_or_nonempty with e | hn
    · subst S
      rw [empty_union]
      exact ⟨.tip B.toList,Regions.leaf (nodup_toList B) setB,⟨small,rfl⟩,rfl⟩
    obtain ⟨A,R,C,za,zr,count,cover,meet,atLeft,edges⟩ := Exact.split h z hn
    obtain ⟨l,hl,fl,bl⟩ := ih A C za (by omega)
    obtain ⟨u,hu,fu,bu⟩ := ih R B zr (by omega)
    refine ⟨.fork B.toList (A ∪ C).toList l u,?_,⟨small,A.card,R.card,count,fl,fu⟩,rfl⟩
    refine Regions.join (X := B) (L := A ∪ C) (R := R ∪ B)
      (nodup_toList B) setB (fun _ => mem_toList) subset_union_right
      cover meet edges hl ?_ hu ?_
    · intro x hx
      rw [bl]
      exact mem_toList.mpr (atLeft x hx)
    · intro x hx
      rw [bu]
      exact mem_toList.mpr (mem_inter.mp hx).2

theorem schedule (width : TreewidthLE G t) :
    ∃ s : Schedule V, Regions G s univ ∧ s.Fits (t+1) (Fintype.card V) ∧ s.root = [] := by
  classical
  obtain ⟨D⟩ := width
  obtain ⟨r,h⟩ := Frontier.complete G t D
  have z : Zone G r t univ ∅ :=
    ⟨by simp,by simp,fun _ _ y _ => mem_univ y,fun _ _ y no => (no (mem_univ y)).elim⟩
  obtain ⟨s,hs,fit,root⟩ := buildZone h (Fintype.card V + 1) univ ∅ z (by simp)
  exact ⟨s,by simpa using hs,by simpa using fit,by simpa using root⟩

theorem binary_iff :
    TreewidthLE G t ↔ ∃ s : Schedule V,
      Regions G s univ ∧ s.Fits (t+1) (Fintype.card V) ∧ s.root = [] := by
  refine ⟨schedule,?_⟩
  rintro ⟨s,hs,fit,_⟩
  have valid : BagTree.Valid G s.bags t :=
    ⟨BagTree.coverage hs,BagTree.size_of_fits fit⟩
  exact valid.treewidth

end

/-- The empty graph uses one empty leaf. Width is truncated at zero. -/
theorem short_iff {n : ℕ} {H : Fin n → Fin n → Prop} {k : ℕ} :
    TreewidthLE H k ↔ ∃ T : BagTree (Fin n),
      BagTree.Valid H T k ∧ (BagTree.write Fin.val T).length = 2*n+1 := by
  constructor
  · intro h
    obtain ⟨s,hs,fit,_⟩ := schedule h
    rw [Fintype.card_fin] at fit
    exact ⟨s.bags,⟨BagTree.coverage hs,BagTree.size_of_fits fit⟩,BagTree.write_length Fin.val fit⟩
  · rintro ⟨T,h,_⟩
    exact h.treewidth

end HasseJump.Frontier.Exact
