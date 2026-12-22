import MathProofs.TomarPencil.Profile
import Mathlib.Data.Finset.Prod

/-! Thirteen complete lines on thirteen points force closure by ordered-pair counting.
The external line bound is kept as an explicit hypothesis. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L}

theorem Arc.closed_of_full {S : Finset P} {T : Finset L}
    (hs : S ⊆ A.K) (ns : S.card = 13) (ht : T ⊆ A.sec) (nt : T.card = 13)
    (full : ∀ l ∈ T, A.block l ⊆ S) : A.Closed S := by
  let pairs (l : L) := (A.block l).offDiag
  have disj : (↑T : Set L).PairwiseDisjoint pairs := by
    intro l hl m hm ne
    apply disjoint_left.mpr
    intro q hq hr
    obtain ⟨a,b,c⟩ := mem_offDiag.mp hq
    obtain ⟨d,e,_⟩ := mem_offDiag.mp hr
    simp only [Arc.mem_block] at a b d e
    exact ne ((A.join q.1 a.2 q.2 c).unique ⟨ht hl,a.1,b.1⟩ ⟨ht hm,d.1,e.1⟩)
  have sub : T.biUnion pairs ⊆ S.offDiag := by
    intro p hp
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp hp
    exact offDiag_mono (full l hl) h
  have count (l) (hl : l ∈ T) : (pairs l).card = 12 := by
    unfold pairs
    rw [offDiag_card, A.block_card (ht hl)]
  have all : T.biUnion pairs = S.offDiag := by
    apply eq_of_subset_of_card_le sub
    rw [card_biUnion disj, sum_congr rfl count, offDiag_card, ns, sum_const, nt]
    decide
  refine ⟨hs,ns,?_⟩
  intro l hl h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.pts l ∩ S).card by omega)
  obtain ⟨y,hy,ne⟩ := exists_mem_ne h x
  obtain ⟨hx,hxs⟩ := mem_inter.mp hx
  obtain ⟨hy,hys⟩ := mem_inter.mp hy
  have hh : (y,x) ∈ S.offDiag := mem_offDiag.mpr ⟨hys,hxs,ne⟩
  rw [← all] at hh
  obtain ⟨m,hm,hp⟩ := mem_biUnion.mp hh
  obtain ⟨a,b,_⟩ := mem_offDiag.mp hp
  have eq := (A.join y (hs hys) x ne).unique ⟨hl,hy,hx⟩
    ⟨ht hm,(A.mem_block.mp a).1,(A.mem_block.mp b).1⟩
  exact eq.symm ▸ full m hm

/-- Tomar's line bound restricted to closed subsets of this arc. -/
def Arc.LineCap (A : Arc P L) : Prop :=
  ∀ l ∈ A.sec, ∀ X Y Z, A.Closed X → A.Closed Y → A.Closed Z →
    A.block l ⊆ X → A.block l ⊆ Y → A.block l ⊆ Z → X = Y ∨ X = Z ∨ Y = Z

namespace Pencil
variable [DecidableEq L] (D : Pencil A)

def fan (R : Finset L) := insert D.o (R.biUnion fun l => (A.block l).erase D.o)

omit [DecidableEq L] in
theorem fan_size {R : Finset L} (h : R ⊆ A.pencil D.o) (n : R.card = 4) :
    (D.fan R).card = 13 := by
  have dij : (↑R : Set L).PairwiseDisjoint fun l => (A.block l).erase D.o := by
    intro l hl m hm ne
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨hne,hx⟩ := mem_erase.mp ha
    obtain ⟨hs,hlo⟩ := A.mem_pencil.mp (h hl)
    obtain ⟨ht,hmo⟩ := A.mem_pencil.mp (h hm)
    exact hne ((A.meet l hs m ht ne).unique
      ⟨(A.mem_block.mp hx).1,(A.mem_block.mp (mem_erase.mp hb).2).1⟩ ⟨hlo,hmo⟩)
  have k (l) (hl : l ∈ R) : ((A.block l).erase D.o).card = 3 := by
    obtain ⟨hl,ho⟩ := A.mem_pencil.mp (h hl)
    rw [card_erase_of_mem (A.mem_block.mpr ⟨ho,D.centre_mem⟩), A.block_card hl]
  rw [fan, card_insert_of_notMem (by simp), card_biUnion dij, sum_congr rfl k, sum_const, n]
  decide

/-- A full bipartite packet supplies these four radials and nine transverse lines.
This formulation allows *any* nine lines carried by the four groups. -/
def Concentrated : Prop :=
  ∃ R T : Finset L, R ⊆ A.pencil D.o ∧ R.card = 4 ∧ T ⊆ A.sec ∧ T.card = 9 ∧
    Disjoint R T ∧ (∀ l ∈ T, A.block l ⊆ D.fan R) ∧
    (∃ x ∈ D.fan R, x ∈ D.zeros) ∧
    ∃ i j, i ≠ j ∧ ∃ l ∈ R, D.X i ∩ D.X j = A.block l

theorem third_plane (h : D.Concentrated) :
    ∃ i j, i ≠ j ∧ ∃ l ∈ A.pencil D.o, D.X i ∩ D.X j = A.block l ∧
      ∃ Z, A.Closed Z ∧ A.block l ⊆ Z ∧ D.X i ≠ Z ∧ D.X j ≠ Z := by
  obtain ⟨R,T,hr,nr,ht,nt,hd,full,⟨x,hx,hz⟩,i,j,ne,l,hl,eq⟩ := h
  have rad (m) (hm : m ∈ R) : A.block m ⊆ D.fan R := by
    intro y hy
    by_cases he : y = D.o
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨m,hm,mem_erase.mpr ⟨he,hy⟩⟩))
  have sub : D.fan R ⊆ A.K := by
    intro y hy
    rcases mem_insert.mp hy with e | h
    · exact e.symm ▸ D.centre_mem
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp h
    exact (A.mem_block.mp (mem_erase.mp hm).2).2
  have rs : R ⊆ A.sec := fun _ h => (A.mem_pencil.mp (hr h)).1
  have cl := Arc.closed_of_full sub (D.fan_size hr nr) (union_subset rs ht)
    (by rw [card_union_of_disjoint hd,nr,nt]) (by
      intro m hm
      exact (mem_union.mp hm).elim (rad m) (full m))
  exact ⟨i,j,ne,l,hr hl,eq,D.fan R,cl,rad l hl,
    fun e => (D.mem_zeros.mp hz).2 i (e.symm ▸ hx),
    fun e => (D.mem_zeros.mp hz).2 j (e.symm ▸ hx)⟩

omit [DecidableEq L] in
theorem plane_ne {i j} (ne : i ≠ j) : D.X i ≠ D.X j := by
  intro e
  have k := D.pair_size i j ne
  rw [e,inter_self,(D.plane j).size] at k
  contradiction

theorem concentration_forces_third (h : D.Concentrated) : ¬ A.LineCap := by
  intro cap
  obtain ⟨i,j,ne,l,hl,eq,Z,hZ,r,a,b⟩ := D.third_plane h
  have k := cap l (A.mem_pencil.mp hl).1 _ _ _ (D.plane i) (D.plane j) hZ
    (by rw [← eq]; exact inter_subset_left) (by rw [← eq]; exact inter_subset_right) r
  exact k.elim (D.plane_ne ne) (fun h => h.elim a b)

end Pencil
end TomarPencil
