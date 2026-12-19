import MathProofs.TomarPencil.Crossing

/-! Only arrays exhibiting the specified three subarrays need to be excluded
to handle a concentrated pencil. This avoids invoking a global line bound. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {A : Arc P L}

def NoTripletExtension (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ E : T.Extension, ¬ T.Triplet E.extra

namespace Pencil
variable (D : Pencil A)

theorem second_axis (h : D.Concentrated) :
    ∃ F G : Axis A, D.o ∈ A.block F.line ∧ D.o ∈ A.block G.line ∧ F.line ≠ G.line ∧
      ∃ X ∈ F.planes, X ∈ G.planes := by
  obtain ⟨i,j,ne,l,hl,eq,Z,hZ,r,a,b⟩ := D.third_plane h
  obtain ⟨F,ef,_⟩ := Arc.axis_of_three (A.mem_pencil.mp hl).1 (D.plane i) (D.plane j) hZ
    (by rw [← eq]; exact inter_subset_left) (by rw [← eq]; exact inter_subset_right) r
    (D.plane_ne ne) a b
  subst l
  have o := (A.mem_pencil.mp hl).2
  have u := A.mem_block.mpr (show D.o ∈ A.pts F.line ∧ D.o ∈ A.K from ⟨o,D.centre_mem⟩)
  have t : ∀ i j : Fin 4, i ≠ j → ∃ k s, k ≠ s ∧ i ≠ k ∧ j ≠ k ∧ i ≠ s ∧ j ≠ s := by
    decide +kernel
  obtain ⟨k,s,ks,ik,jk,is,js⟩ := t i j ne
  obtain ⟨m,hm,e⟩ := D.shared k s ks
  have v : D.o ∈ A.block m := A.mem_block.mpr ⟨(A.mem_pencil.mp hm).2,D.centre_mem⟩
  obtain ⟨x,hx,n⟩ := exists_mem_ne (show 1 < (A.block F.line).card by
    rw [A.block_card F.sec]; decide) D.o
  have ht := hx
  rw [← eq] at ht
  obtain ⟨xi,xj⟩ := mem_inter.mp ht
  have nk := D.distinct x n i j k ne ik jk xi xj
  have ns := D.distinct x n i j s ne is js xi xj
  have d : F.line ≠ m := by
    intro he
    rw [he,← e] at hx
    exact nk (mem_inter.mp hx).1
  obtain ⟨X,hX,g⟩ := F.contains_line u v (A.mem_pencil.mp hm).1
  have z := F.common _ hX hx
  obtain ⟨G,w,y⟩ := Arc.axis_of_three (A.mem_pencil.mp hm).1 (D.plane k) (D.plane s)
    (F.closed _ hX) (by rw [← e]; exact inter_subset_left)
    (by rw [← e]; exact inter_subset_right) g (D.plane_ne ks)
    (fun a => nk (a.symm ▸ z)) (fun a => ns (a.symm ▸ z))
  exact ⟨F,G,u,by rw [w]; exact v,by rw [w]; exact d,X,hX,y⟩

theorem triplet (h : D.Concentrated) : ∃ T : TD P L, ∃ E : T.Extension, T.Triplet E.extra := by
  obtain ⟨F,G,u,v,n,X,hX,g⟩ := D.second_axis h
  exact ⟨F.design,F.extension,F.crossing G u v n hX g⟩

theorem exclude_concentrated (h : NoTripletExtension P L) : ¬ D.Concentrated := by
  intro k
  obtain ⟨T,E,t⟩ := D.triplet k
  exact h T E t

end Pencil
end TomarPencil
