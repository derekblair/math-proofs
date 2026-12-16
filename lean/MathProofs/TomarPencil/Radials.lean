import MathProofs.TomarPencil.Covers
import MathProofs.TomarPencil.Endpoints

/-! Index the nine points outside K on a two-zero secant by their radials.
Singleton directions and the directions of each other packet occur exactly once. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L}

namespace Pencil
variable (D : Pencil A) {p q : Fin 3} {x y : P} {l d m : L} {b : Bool}

theorem shared_mark (hd : d ∈ A.pencil D.o) (hm : m ∈ A.pencil D.o)
    (e : D.mark d = D.mark m) (h : 1 < (D.mark d).card) : d = m := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) h)
  obtain ⟨j,hj,ne⟩ := exists_mem_ne h i
  obtain ⟨k,hk,u⟩ := D.shared j i ne
  have eq (n) (hn : n ∈ A.pencil D.o) (t : D.mark d = D.mark n) : n = k := by
    have sn : A.block n ⊆ A.block k := by
      rw [← u]
      exact subset_inter (D.mem_mark.mp (t ▸ hj)) (D.mem_mark.mp (t ▸ hi))
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D.tripleOn n).card by rw [D.triple_size hn]; decide)
    exact D.at_centre hn hk hz
      (mem_erase.mpr ⟨(mem_erase.mp hz).1,sn (mem_erase.mp hz).2⟩)
  exact (eq d hd rfl).trans (eq m hm e).symm

theorem double_radial (hd : d ∈ A.pencil D.o) (e : D.mark d = side p b) :
    D.tripleOn d = D.group p b := by
  obtain ⟨m,hm,h,k⟩ := D.group_line p b
  have eq := D.shared_mark hd hm (e.trans k.symm) (by rw [e,side_size]; decide)
  rw [eq]; exact h.symm

theorem other_radial (hl : l ∈ D.packet p) (hd : d ∈ A.pencil D.o)
    (eq : D.mark d = side q b) (ne : p ≠ q) :
    ∃! x, x ∈ A.pts l \ A.K ∧ x ∈ A.pts d := by
  have h := (D.mem_packet.mp hl).1
  have dis : Disjoint (A.block l) (A.block d) := by
    rw [disjoint_left]
    intro x ha hc
    have a := (A.mem_block.mp ha).1
    have ho := (D.exterior_of_edge h.1 (Or.inr h.2)).2
    have g : x ∈ D.tripleOn d := mem_erase.mpr ⟨fun e => ho (e ▸ a),hc⟩
    rw [D.double_radial hd eq] at g
    exact ne ((D.packet_partition h).unique hl
      ((D.packet_iff h b).mpr (show D.touches l q b from ⟨x,mem_inter.mpr ⟨a,g⟩⟩)))
  obtain ⟨x,⟨hx,ha,hc⟩,u⟩ := A.common_row h.1 (A.mem_pencil.mp hd).1 dis
  exact ⟨x,⟨mem_sdiff.mpr ⟨(A.mem_pencil.mp ha).2,hx⟩,(A.mem_pencil.mp hc).2⟩,
    fun _ hy => u _ ⟨(mem_sdiff.mp hy.1).2,A.mem_pencil.mpr ⟨h.1,(mem_sdiff.mp hy.1).1⟩,
      A.mem_pencil.mpr ⟨(A.mem_pencil.mp hd).1,hy.2⟩⟩⟩

theorem misses_own (hd : d ∈ A.pencil D.o) (eq : D.mark d = side p b)
    (hx : x ∉ A.K) (a : x ∈ A.pts d) : (D.cells x p).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro l h
  have hm := (mem_filter.mp h).1
  have t := (D.mem_packet.mp hm).1
  have ne : l ≠ d := by
    rintro rfl
    exact (D.exterior_of_edge t.1 (Or.inr t.2)).2 (A.mem_pencil.mp hd).2
  obtain ⟨u,hu⟩ := (D.packet_iff t b).mp hm
  obtain ⟨ha,hg⟩ := mem_inter.mp hu
  have m : u ∈ D.tripleOn d := (D.double_radial hd eq).symm ▸ hg
  exact disjoint_left.mp (A.row_disjoint hx (D.cell_in_row h)
    (A.mem_pencil.mpr ⟨(A.mem_pencil.mp hd).1,a⟩) ne)
    (A.mem_block.mpr ⟨ha,(D.group_point hg).1⟩) (mem_erase.mp m).2

variable [DecidableEq L]

theorem mark_unique (hd : d ∈ A.pencil D.o) (hm : m ∈ A.pencil D.o)
    (e : D.mark d = D.mark m) (h : 0 < (D.mark d).card) : d = m := by
  by_cases hs : 1 < (D.mark d).card
  · exact D.shared_mark hd hm e hs
  obtain ⟨i,t⟩ := card_eq_one.mp (show (D.mark d).card = 1 by omega)
  let F := (A.pencil D.o).filter fun n => A.block n ⊆ D.X i
  have hf : F.card = 4 := Arc.inside_at (D.plane i) (D.centre i)
  have hdin : d ∈ F := mem_filter.mpr ⟨hd,D.mem_mark.mp (by rw [t]; simp)⟩
  have hmin : m ∈ F := mem_filter.mpr ⟨hm,D.mem_mark.mp (by rw [← e,t]; simp)⟩
  by_contra hn
  have h' (p : Fin 3) : ∃ l ∈ A.pencil D.o, D.mark l = side p (facing i p) := by
    obtain ⟨n,hn,_,r⟩ := D.group_line p (facing i p)
    exact ⟨n,hn,r⟩
  choose f hf' using h'
  have inj : Function.Injective f := by
    intro p q he
    exact (side_injective _ _ _ _
      (((hf' p).2.symm.trans (congrArg D.mark he)).trans (hf' q).2)).1
  have sub : univ.image f ⊆ (F.erase d).erase m := by
    intro l hl
    obtain ⟨p,_,rfl⟩ := mem_image.mp hl
    have k := (hf' p).2
    have v : i ∈ D.mark (f p) := by rw [k,facing_spec]
    have n : (D.mark (f p)).card = 2 := by rw [k,side_size]
    have nd : f p ≠ d := by intro he; rw [he,t,card_singleton] at n; contradiction
    have nm : f p ≠ m := by intro he; rw [he,← e,t,card_singleton] at n; contradiction
    exact mem_erase.mpr ⟨nm,mem_erase.mpr ⟨nd,mem_filter.mpr ⟨(hf' p).1,D.mem_mark.mp v⟩⟩⟩
  have k := card_le_card sub
  rw [card_image_of_injective _ inj, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hn,hmin⟩),
    card_erase_of_mem hdin,hf] at k
  simp at k

end Pencil
end TomarPencil
