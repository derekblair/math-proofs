import MathProofs.TomarPencil.Deficits

/-! A graph edge is a disjoint pair of cells, named by its unique meeting row.
Its color is the double label of that row's radial. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L]

structure Board.Coloring (B : Board P L) (p : Fin 3) where
  points : Finset P
  duo : P → Finset L
  color : P → Finset (Fin 4)
  pair : ∀ x ∈ points, (duo x).card = 2 ∧ duo x ⊆ B.grid p
  allowed : ∀ x ∈ points, ∃ r b, p ≠ r ∧ color x = side r b
  links : ∀ l ∈ B.grid p, ∀ m ∈ B.grid p, l ≠ m →
    (Disjoint (B.ends l) (B.ends m) ∧ Disjoint (B.posts l) (B.posts m) ↔
      ∃! x, x ∈ points ∧ l ∈ duo x ∧ m ∈ duo x)
  proper : ∀ x ∈ points, ∀ y ∈ points, color x = color y → ∀ l ∈ duo x, l ∈ duo y → x = y
  quota : ∀ q r, p ≠ q → p ≠ r → q ≠ r → ∀ l ∈ B.grid p,
    degree (points.filter fun x => ∃ b, color x = side r b) duo l +
      ∑ z ∈ B.ends l, B.deficit q z = 3

namespace Pencil
variable {A : Arc P L} (D : Pencil A) {x y : P} {l m : L} {p q r : Fin 3}

def meetings (p : Fin 3) := (A.sec.biUnion A.pts).filter fun x =>
    x ∉ A.K ∧ (D.cells x p).card = 2

omit [DecidableEq L] in
theorem mem_meetings : x ∈ D.meetings p ↔ x ∉ A.K ∧ (D.cells x p).card = 2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (D.cells x p).card by rw [h.2]; decide)
  exact mem_biUnion.mpr ⟨l,A.mem_pencil.mp (D.cell_in_row hl)⟩

theorem linked (hl : l ∈ D.packet p) (hm : m ∈ D.packet p) (ne : l ≠ m) :
    Disjoint (D.edge l) (D.edge m) ∧ Disjoint (D.board.posts l) (D.board.posts m) ↔
      ∃! x, x ∈ D.meetings p ∧ l ∈ D.cells x p ∧ m ∈ D.cells x p := by
  constructor
  · rintro ⟨a,b⟩
    have d : Disjoint (A.block l) (A.block m) := by
      apply disjoint_left.mpr
      intro x hx hy
      by_cases h : x ∈ D.zeros
      · exact disjoint_left.mp a (mem_inter.mpr ⟨(A.mem_block.mp hx).1,h⟩)
          (mem_inter.mpr ⟨(A.mem_block.mp hy).1,h⟩)
      exact disjoint_left.mp b (mem_sdiff.mpr ⟨hx,h⟩) (mem_sdiff.mpr ⟨hy,h⟩)
    obtain ⟨x,⟨hx,k,t⟩,u⟩ := A.common_row (D.mem_packet.mp hl).1.1 (D.mem_packet.mp hm).1.1 d
    have i : l ∈ D.cells x p := mem_filter.mpr ⟨hl,(A.mem_pencil.mp k).2⟩
    have j : m ∈ D.cells x p := mem_filter.mpr ⟨hm,(A.mem_pencil.mp t).2⟩
    have h := one_lt_card.mpr ⟨l,i,m,j,ne⟩
    have s := D.at_most_two hx p
    exact ⟨x,⟨D.mem_meetings.mpr ⟨hx,by omega⟩,i,j⟩,fun y hy =>
      u y ⟨(D.mem_meetings.mp hy.1).1,D.cell_in_row hy.2.1,D.cell_in_row hy.2.2⟩⟩
  rintro ⟨x,⟨hx,i,j⟩,_⟩
  have h := disjoint_left.mp (A.row_disjoint (D.mem_meetings.mp hx).1
    (D.cell_in_row i) (D.cell_in_row j) ne)
  constructor <;> apply disjoint_left.mpr <;> intro z a b
  · have k := (D.mem_zeros.mp (mem_inter.mp a).2).1
    exact h (A.mem_block.mpr ⟨(mem_inter.mp a).1,k⟩) (A.mem_block.mpr ⟨(mem_inter.mp b).1,k⟩)
  exact h (mem_sdiff.mp a).1 (mem_sdiff.mp b).1

theorem same_color (hx : x ∈ D.meetings p) (hy : y ∈ D.meetings p)
    (e : D.tag x = D.tag y) (a : l ∈ D.cells x p) (b : l ∈ D.cells y p) : x = y := by
  obtain ⟨q,c,n,t⟩ := D.partner_label (D.mem_meetings.mp hx).1 (D.mem_meetings.mp hx).2
  have h := D.other_radial (mem_filter.mp a).1 (D.ray_mem x) t n
  have k := (D.tag_iff (D.mem_meetings.mp hy).1 (D.ray_mem x)
    (by change 0 < (D.tag x).card; rw [t,side_size]; decide)).mp e.symm
  exact h.unique ⟨mem_sdiff.mpr ⟨(mem_filter.mp a).2,(D.mem_meetings.mp hx).1⟩,D.ray_on _⟩
    ⟨mem_sdiff.mpr ⟨(mem_filter.mp b).2,(D.mem_meetings.mp hy).1⟩,k⟩

noncomputable def coloring (p) : D.board.Coloring p where
  points := D.meetings p
  duo x := D.cells x p
  color := D.tag
  pair _ h := ⟨(D.mem_meetings.mp h).2,filter_subset _ _⟩
  allowed _ h := D.partner_label (D.mem_meetings.mp h).1 (D.mem_meetings.mp h).2
  links _ h _ t ne := D.linked h t ne
  proper _ h _ t e _ a b := D.same_color h t e a b
  quota := by
    intro q r a b c l hl
    have e : ((D.meetings p).filter fun x => ∃ d, D.tag x = side r d).filter
        (fun x => l ∈ D.cells x p) = D.partners l p r := by
      ext x
      have k : l ∈ D.packet p := hl
      rw [partners,doubles,mem_filter,mem_filter,mem_filter,mem_filter,D.mem_meetings,mem_sdiff]
      simp only [cells,mem_filter,k]
      tauto
    rw [degree,e]
    exact (D.quota hl a b c).2

end Pencil
end TomarPencil
