import MathProofs.TomarPencil.Capacity
import Mathlib.Data.Fintype.EquivFin

/-! The three partitions of four indices encode the six double groups.
All labels below are recovered from the actual incidence relation. -/
namespace TomarPencil
open Finset

def side (p : Fin 3) (b : Bool) : Finset (Fin 4) :=
  if b then ({0,p.succ} : Finset (Fin 4))ᶜ else {0,p.succ}

theorem side_flip (p : Fin 3) (b : Bool) : side p (!b) = (side p b)ᶜ := by
  cases b <;> simp [side]

theorem side_size : ∀ p b, (side p b).card = 2 := by decide +kernel

theorem side_injective : ∀ p b q c, side p b = side q c → p = q ∧ b = c := by
  decide +kernel

theorem side_exhaust {s : Finset (Fin 4)} (hs : s.card = 2) :
    ∃ p b, s = side p b := by
  have h : ∀ i j : Fin 4, i ≠ j → ∃ p b, ({i,j} : Finset (Fin 4)) = side p b := by
    decide +kernel
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hs
  exact h i j ne

namespace Pencil
variable {P L : Type*} [DecidableEq P] {A : Arc P L}
variable (D : Pencil A) {d l : L} {x y : P} {p q : Fin 3} {b c : Bool}

def label (x : P) := univ.filter fun i => x ∈ D.X i
def mark (d : L) := univ.filter fun i => A.block d ⊆ D.X i
def group (p : Fin 3) (b : Bool) := (A.K.erase D.o).filter fun x => D.label x = side p b
def edge (l : L) := A.pts l ∩ D.zeros

@[simp] theorem mem_label {i} : i ∈ D.label x ↔ x ∈ D.X i := by simp [label]
@[simp] theorem mem_mark {i} : i ∈ D.mark d ↔ A.block d ⊆ D.X i := by simp [mark]
theorem label_size : (D.label x).card = D.depth x := by rw [label,card_filter]; rfl
theorem mark_size : (D.mark d).card = D.inside d := by rw [mark,card_filter]; rfl

theorem label_radial (hd : d ∈ A.pencil D.o) (hx : x ∈ A.block d) (ne : x ≠ D.o) :
    D.label x = D.mark d := by
  obtain ⟨hs,ho⟩ := A.mem_pencil.mp hd
  ext i
  rw [D.mem_label,D.mem_mark]
  exact ⟨D.radial_closed hs ho (A.mem_block.mp hx).1 ne i,fun s => s hx⟩

theorem group_eq (p) (b) {i j} (hn : i ≠ j) (he : side p b = {i,j}) :
    D.group p b = (D.X i ∩ D.X j).erase D.o := by
  ext x
  simp only [group, mem_filter, mem_erase, mem_inter, he]
  constructor
  · rintro ⟨⟨hnx,_⟩,h⟩
    exact ⟨hnx,D.mem_label.mp (h.symm ▸ (by simp : i ∈ ({i,j} : Finset _))),
      D.mem_label.mp (h.symm ▸ (by simp : j ∈ ({i,j} : Finset _)))⟩
  · rintro ⟨hne,hx,hy⟩
    refine ⟨⟨hne,(D.plane i).sub hx⟩, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · exact insert_subset (D.mem_label.mpr hx) (singleton_subset_iff.mpr (D.mem_label.mpr hy))
    · rw [D.label_size]
      simpa [hn] using D.depth_le hne

theorem group_size (p) (b) : (D.group p b).card = 3 := by
  obtain ⟨i,j,hn,e⟩ := card_eq_two.mp (side_size p b)
  rw [D.group_eq p b hn e, card_erase_of_mem (mem_inter.mpr ⟨D.centre i,D.centre j⟩),
    D.pair_size i j hn]

theorem group_line (p) (b) :
    ∃ d ∈ A.pencil D.o, D.group p b = (A.block d).erase D.o ∧ D.mark d = side p b := by
  obtain ⟨i,j,hn,e⟩ := card_eq_two.mp (side_size p b)
  obtain ⟨d,hd,h⟩ := D.shared i j hn
  have k := D.group_eq p b hn e
  rw [h] at k
  refine ⟨d,hd,k,?_⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.group p b).card by rw [D.group_size]; decide)
  have t := (mem_filter.mp hx).2
  rw [k] at hx
  rw [← D.label_radial hd (mem_erase.mp hx).2 (mem_erase.mp hx).1]
  exact t

theorem group_unique (h : x ∈ D.group p b) (k : x ∈ D.group q c) : p = q ∧ b = c :=
  side_injective p b q c ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)

theorem group_nonzero (hx : x ∈ D.group p b) : x ∉ D.zeros := by
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  intro hz
  have e := (D.depth_zero (mem_erase.mp hx).2).mpr hz
  rw [← D.label_size,h,side_size] at e
  contradiction

theorem exterior_of_edge (hl : l ∈ A.sec) (hz : D.z l = 1 ∨ D.z l = 2) :
    D.inside l = 0 ∧ D.o ∉ A.pts l := by
  have h : D.inside l = 0 := by
    by_contra hn
    have := D.z_inside hn
    omega
  exact ⟨h,fun ho => by have := D.radial_zero hl ho h; omega⟩

theorem trace_unique (hl : l ∈ A.sec) (hi : D.inside l = 0) (i : Fin 4) :
    ∃! x, x ∈ A.pts l ∧ x ∈ D.X i := by
  simpa only [mem_inter] using card_eq_one_iff_existsUnique.mp
    (A.trace_one (D.plane i) hl (D.inside_free hi i))

theorem exterior_double (hl : l ∈ A.sec) (hi : D.inside l = 0)
    (hx : x ∈ A.pts l) (hy : y ∈ A.pts l) (hn : x ≠ y) :
    Disjoint (D.label x) (D.label y) := by
  apply disjoint_left.mpr
  intro i a b
  exact hn ((D.trace_unique hl hi i).unique ⟨hx,D.mem_label.mp a⟩ ⟨hy,D.mem_label.mp b⟩)

theorem nonzero_count (hl : l ∈ A.sec) :
    (A.block l \ D.zeros).card + D.z l = 4 := by
  have h := card_sdiff_add_card_inter (A.block l) D.zeros
  rw [A.block_card hl, Arc.block, inter_assoc,
    inter_eq_right.mpr (show D.zeros ⊆ A.K from sdiff_subset)] at h
  exact h

end Pencil
end TomarPencil
