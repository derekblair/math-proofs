import MathProofs.HasseJump.ExpressionExteriorContact
import MathProofs.HasseJump.ExpressionExteriorTails

/-! # A lower bound from the shortest edge in the given numbering -/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Finset
open Cuts.Numeric (code inside)
open Profiles (target)

private theorem window_iff (n : ℕ) (ij : ℕ × ℕ) (x : Fin n) :
    x.val ∈ window n (List.range n) ij ↔
      min ij.1 n - ij.2 ≤ x.val ∧ x.val < min ij.1 n := by
  rw [window,Frontier.listing,List.mem_filter,decide_eq_true_eq,List.mem_toFinset,
    List.take_reverse,List.mem_reverse,List.mem_drop_iff_getElem]
  simp only [List.getElem_take,List.getElem_range,List.length_take,List.length_range]
  constructor
  · rintro ⟨_,i,h,e⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨List.mem_range.mpr x.isLt,x.val-(min ij.1 n-ij.2),by omega,by omega⟩

theorem span {p : Poset} {S : Finset (Fin p.code.N)} (h : Listed (natural p) S)
    (x) (hx : x ∈ S) (y) (hy : y ∈ S) : x.val + 1 ≤ y.val + S.card := by
  obtain ⟨ij,_,e⟩ := List.mem_map.mp h
  have bound (z : Fin p.code.N) : z ∈ S ↔
      min ij.1 p.code.N - ij.2 ≤ z.val ∧ z.val < min ij.1 p.code.N := by
    rw [← inside S z,← e,window_iff]
  have a := (bound x).mp hx
  have b := (bound y).mp hy
  have sub : Icc y.val x.val ⊆ S.image Fin.val := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    let z : Fin p.code.N := ⟨i,r.trans_lt x.isLt⟩
    exact mem_image.mpr ⟨z,(bound z).mpr ⟨b.1.trans l,r.trans_lt a.2⟩,rfl⟩
  have le := (card_le_card sub).trans card_image_le
  rw [Nat.card_Icc] at le
  omega

theorem short_edge {d : Bool} {p : Poset} {k : ℕ} (red : Reduced (target d p))
    (hit : Contact (target d p) univ) (h : AdmitsOn d p (natural p) k) :
    ∃ x y, target d p x y ∧ x.val + 1 ≤ y.val + k ∧ y.val + 1 ≤ x.val + k := by
  obtain ⟨t,g,pres⟩ := h
  have all : t.verts = univ := eq_univ_of_forall pres.2.1
  obtain ⟨S,m,⟨x,hx,y,hy,e⟩,le⟩ :=
    first_contact (Cuts.no_loop d p) red pres.context g (by rwa [all])
  have a := span m x hx y hy
  have b := span m y hy x hx
  exact ⟨x,y,e,by omega,by omega⟩

end HasseJump.Clique.Search.Exterior
