import MathProofs.TomarPencil.Slots

/-! Extract the four actual projected exact covers. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L}

theorem Arc.outside_count {d : L} (hd : d ∈ A.sec) : (A.pts d \ A.K).card = 9 := by
  have h := card_sdiff_add_card_inter (A.pts d) A.K
  rw [A.length d hd,A.four d hd] at h
  omega

namespace Pencil
variable (D : Pencil A) {x : P} {d l : L} {i : Fin 4} {p : Fin 3}

theorem cell_in_row (h : l ∈ D.cells x p) : l ∈ A.pencil x := by
  obtain ⟨h,a⟩ := mem_filter.mp h
  exact A.mem_pencil.mpr ⟨(D.mem_packet.mp h).1.1,a⟩

theorem all_cell_rows (hd : d ∈ A.pencil D.o) (hm : D.mark d = {i})
    (hl : l ∈ D.packet p) : ∃! x, x ∈ A.pts d \ A.K ∧ l ∈ D.cells x p := by
  have h := (D.mem_packet.mp hl).1
  obtain ⟨u,hu⟩ := (D.packet_iff h (facing i p)).mp hl
  obtain ⟨a,hu⟩ := mem_inter.mp hu
  obtain ⟨x,⟨hx,h⟩,s⟩ := D.on_singleton hd hm hu a h.1
    (D.exterior_of_edge h.1 (Or.inr h.2)).1
  exact ⟨x,⟨hx,mem_filter.mpr ⟨hl,(A.mem_pencil.mp h).2⟩⟩,fun y hy =>
    s y ⟨hy.1,D.cell_in_row hy.2⟩⟩

theorem all_slot_rows (hd : d ∈ A.pencil D.o) (hm : D.mark d = {i})
    {u z : P} (h : D.board.Slot p (facing i p) u z) :
    ∃! x, x ∈ A.pts d \ A.K ∧ D.extraAt i x p u z := by
  obtain ⟨l,hl,s⟩ := D.slot_line h
  obtain ⟨x,⟨hx,a⟩,t⟩ := D.on_singleton hd hm hl.2.1 hl.2.2.2.1 hl.1.1
    (D.exterior_of_edge hl.1.1 (Or.inl hl.1.2)).1
  refine ⟨x,⟨hx,l,a,hl⟩,?_⟩
  rintro y ⟨hy,m,k,b⟩
  exact t y ⟨hy,s m b ▸ k⟩

variable [DecidableEq L]

theorem row_slot (hd : d ∈ A.pencil D.o) (hm : D.mark d = {i})
    (hx : x ∈ A.pts d \ A.K) (p : Fin 3) :
    ∃! w : P × P, D.extraAt i x p w.1 w.2 := by
  have h := D.one_extra (mem_sdiff.mp hx).2 hd
    (A.mem_pencil.mpr ⟨(A.mem_pencil.mp hd).1,(mem_sdiff.mp hx).1⟩) hm p
  obtain ⟨l,hl,s⟩ := card_eq_one_iff_existsUnique.mp h
  obtain ⟨a,u,z,k⟩ := (D.extra_iff hx hd i p).mp hl
  refine ⟨(u,z),⟨l,a,k⟩,?_⟩
  rintro ⟨v,w⟩ ⟨m,c,b⟩
  have eq := s m ((D.extra_iff hx hd i p).mpr ⟨c,v,w,b⟩)
  subst m
  obtain ⟨_,_,e,f⟩ := D.carries_unique b k
  exact Prod.ext e f

/-- Each outside point of a singleton radial yields six projected objects.
The nine rows partition the cells and every slot in the three active groups. -/
def projection (hd : d ∈ A.pencil D.o) (hm : D.mark d = {i}) : D.board.Cover i where
  rows := A.pts d \ A.K
  pick x p l := l ∈ D.cells x p
  fill x p u z := D.extraAt i x p u z
  size := Arc.outside_count (A.mem_pencil.mp hd).1
  pick_in _ _ _ _ h := (mem_filter.mp h).1
  fill_in := by
    rintro _ _ _ _ _ ⟨_,_,h⟩
    exact D.carries_slot h
  one_cell _ hx p := card_eq_one_iff_existsUnique.mp (D.one_cell (mem_sdiff.mp hx).2 hd
    (A.mem_pencil.mpr ⟨(A.mem_pencil.mp hd).1,(mem_sdiff.mp hx).1⟩) hm p)
  one_slot _ hx p := D.row_slot hd hm hx p
  all_cells _ _ h := D.all_cell_rows hd hm h
  all_slots _ _ _ h := D.all_slot_rows hd hm h
  cells_disjoint := by
    intro x hx p q l m ne hl hk
    have diff : l ≠ m := by
      rintro rfl
      exact ne (D.board_valid.index p q l (mem_filter.mp hl).1 (mem_filter.mp hk).1)
    apply disjoint_left.mpr
    intro z a b
    have h := D.mem_zeros.mp (mem_inter.mp a).2
    exact disjoint_left.mp (A.row_disjoint (mem_sdiff.mp hx).2 (D.cell_in_row hl)
      (D.cell_in_row hk) diff) (A.mem_block.mpr ⟨(mem_inter.mp a).1,h.1⟩)
        (A.mem_block.mpr ⟨(mem_inter.mp b).1,h.1⟩)
  slots_disjoint := by
    rintro x hx p q u v z w ne ⟨l,hl,a⟩ ⟨m,hm,b⟩ rfl
    have diff : l ≠ m := by
      rintro rfl
      exact ne (D.carries_unique a b).1
    have h := (D.mem_zeros.mp a.2.2.1).1
    exact disjoint_left.mp (A.row_disjoint (mem_sdiff.mp hx).2 hl hm diff)
      (A.mem_block.mpr ⟨a.2.2.2.2,h⟩) (A.mem_block.mpr ⟨b.2.2.2.2,h⟩)
  avoid := by
    rintro x hx p q l u z hl ⟨m,hk,a⟩
    have diff : l ≠ m := by
      rintro rfl
      have t := (D.mem_packet.mp (mem_filter.mp hl).1).1.2
      have w := a.1.2
      omega
    have h := disjoint_left.mp (A.row_disjoint (mem_sdiff.mp hx).2 (D.cell_in_row hl) hk diff)
    refine ⟨fun hz => ?_,fun hu => ?_⟩
    · have v := (D.mem_zeros.mp a.2.2.1).1
      exact h (A.mem_block.mpr ⟨(mem_inter.mp hz).1,v⟩) (A.mem_block.mpr ⟨a.2.2.2.2,v⟩)
    · exact h (mem_sdiff.mp hu).1 (A.mem_block.mpr ⟨a.2.2.2.1,(D.group_point a.2.1).1⟩)

end Pencil
end TomarPencil
