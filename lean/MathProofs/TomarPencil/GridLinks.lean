import MathProofs.TomarPencil.Diagonals

/-! Count disjoint cells in a packet and recover the two kinds of links
from the quotas. This works for every sieved board. -/
namespace TomarPencil.Board
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L}
variable {p q r : Fin 3} {l m : L}

def link (B : Board P L) (l m : L) :=
  if Disjoint (B.ends l) (B.ends m) ∧ Disjoint (B.posts l) (B.posts m) then 1 else 0

omit [DecidableEq L] in
theorem Valid.contact (h : B.Valid) (hl : l ∈ B.grid p) (hm : m ∈ B.grid p) (ne : m ≠ l) :
    (B.ends m ∩ B.ends l).card + (B.posts m ∩ B.posts l).card + B.link l m = 1 := by
  have a : (B.ends m ∩ B.ends l).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra n
    obtain ⟨_,s,k⟩ := h.edge _ _ hm
    obtain ⟨u,v⟩ := mem_inter.mp hx
    obtain ⟨i,j⟩ := mem_inter.mp hy
    exact ne ((h.complete _ (s u) _ (s i) n (k _ u _ i n)).unique
      ⟨⟨p,hm⟩,u,i⟩ ⟨⟨p,hl⟩,v,j⟩)
  have b : (B.posts m ∩ B.posts l).card ≤ 1 := by
    by_contra! n
    have sub := eq_of_subset_of_card_le (inter_subset_right (s₁ := B.posts m) (s₂ := B.posts l))
      (by rw [(h.coordinates _ _ hl).1]; omega)
    have inc : B.posts l ⊆ B.posts m := inter_eq_right.mp sub
    obtain ⟨x,hx,y,hy,e⟩ := h.coords hl
    have i : x ∈ B.posts l := by simp [e]
    have j : y ∈ B.posts l := by simp [e]
    exact ne ((h.square p _ hx _ hy).unique ⟨hm,inc i,inc j⟩ ⟨hl,i,j⟩)
  have c : (B.posts m ∩ B.posts l).card ≠ 0 → (B.ends m ∩ B.ends l).card = 0 := by
    intro n
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
    obtain ⟨i,j⟩ := mem_inter.mp hx
    obtain ⟨_,k⟩ := h.post_in hm i
    exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (h.matching _ _ _ k _ hm _ hl ne i j))
  have t (S T : Finset P) : Disjoint S T ↔ (T ∩ S).card = 0 := by
    rw [disjoint_comm,disjoint_iff_inter_eq_empty,card_eq_zero]
  unfold link
  split
  · rename_i d
    rw [(t _ _).mp d.1,(t _ _).mp d.2]
  · rename_i d
    have k : ¬ ((B.ends m ∩ B.ends l).card = 0 ∧ (B.posts m ∩ B.posts l).card = 0) :=
      fun h => d ⟨(t _ _).mpr h.1,(t _ _).mpr h.2⟩
    omega

theorem Sieved.links (h : B.Sieved) (hl : l ∈ B.grid p) :
    ∑ m ∈ B.grid p, B.link l m = ∑ z ∈ B.ends l, B.deficit p z := by
  have g (m) (hm : m ∈ B.grid p) :
      (B.ends m ∩ B.ends l).card + (B.posts m ∩ B.posts l).card + B.link l m =
      1 + (if m = l then 3 else 0) := by
    by_cases n : m = l
    · subst m
      have k := (h.valid.edge _ _ hl).1
      have z : B.ends l ≠ ∅ := by intro e; rw [e] at k; contradiction
      simp [link,z,k,(h.valid.coordinates _ _ hl).1]
    simp only [n,↓reduceIte,add_zero]
    exact h.valid.contact hl hm n
  have a := sum_congr rfl g
  have t (x) (hx : x ∈ B.posts l) : degree (B.grid p) B.posts x = 3 := by
    obtain ⟨_,b⟩ := h.valid.post_in hl hx
    exact h.valid.post_degree b
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← count_reverse,← count_reverse,
    sum_congr rfl t,sum_const,sum_const,(h.valid.coordinates _ _ hl).1,h.valid.size] at a
  have s := sum_congr (s₁ := B.ends l) rfl
    (fun x hx => h.degree_eq p x ((h.valid.edge _ _ hl).2.1 hx))
  rw [sum_add_distrib,sum_const,(h.valid.edge _ _ hl).1] at s
  simp [hl] at a s
  omega

namespace Coloring
variable (C : B.Coloring p)

/-- Number of meetings at which these two cells have the given color family. -/
def count (r : Fin 3) (l m : L) :=
  ((C.points.filter fun x => ∃ b, C.color x = side r b).filter
    fun x => l ∈ C.duo x ∧ m ∈ C.duo x ∧ l ≠ m).card

theorem symm (r : Fin 3) (l m : L) : C.count r l m = C.count r m l := by
  simp only [count,and_left_comm,and_comm,and_assoc,ne_comm]

theorem mass (hl : l ∈ B.grid p) (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    (∑ m ∈ B.grid p, C.count r l m) + ∑ z ∈ B.ends l, B.deficit q z = 3 := by
  let S := (C.points.filter fun x => ∃ d, C.color x = side r d).filter fun x => l ∈ C.duo x
  let f := fun x => (C.duo x).erase l
  have one (x) (hx : x ∈ S) : (f x ∩ B.grid p).card = 1 := by
    obtain ⟨u,t⟩ := mem_filter.mp hx
    obtain ⟨k,v⟩ := C.pair _ (mem_filter.mp u).1
    unfold f
    rw [inter_eq_left.mpr (Subset.trans (erase_subset _ _) v),card_erase_of_mem t,k]
  have e (m) : C.count r l m = degree S f m := by
    unfold count degree
    congr 1
    ext x
    simp only [S,f,mem_filter,mem_erase]
    rw [ne_comm (a := l) (b := m)]
    tauto
  simp_rw [e]
  rw [count_reverse,sum_congr rfl one,sum_const,smul_eq_mul,mul_one]
  exact C.quota _ _ a b c _ hl

theorem total (h : B.Sieved) (hl : l ∈ B.grid p) (a : p ≠ q) (b : p ≠ r) (c : q ≠ r)
    (hm : m ∈ B.grid p) : C.count r l m + C.count q l m = B.link l m := by
  have le (n) (hn : n ∈ B.grid p) : B.link l n ≤ C.count r l n + C.count q l n := by
    unfold link
    split
    · rename_i d
      have ne : l ≠ n := by
        rintro rfl
        have k := (h.valid.edge _ _ hl).1
        rw [disjoint_self.mp d.1] at k; contradiction
      obtain ⟨x,⟨hx,i,j⟩,_⟩ := (C.links _ hl _ hn ne).mp d
      obtain ⟨s,t,v,w⟩ := C.allowed _ hx
      have mem := mem_univ s
      rw [three_indices a b c,mem_insert,mem_insert,mem_singleton] at mem
      rcases mem with rfl | rfl | rfl
      · contradiction
      · exact le_trans (card_pos.mpr ⟨x,mem_filter.mpr
          ⟨mem_filter.mpr ⟨hx,⟨t,w⟩⟩,i,j,ne⟩⟩ : 0 < C.count s l n) (Nat.le_add_left _ _)
      exact le_trans (card_pos.mpr ⟨x,mem_filter.mpr
        ⟨mem_filter.mpr ⟨hx,⟨t,w⟩⟩,i,j,ne⟩⟩ : 0 < C.count s l n) (Nat.le_add_right _ _)
    exact Nat.zero_le _
  by_contra n
  have lt := sum_lt_sum le ⟨m,hm,lt_of_le_of_ne (le _ hm) (Ne.symm n)⟩
  rw [h.links hl,sum_add_distrib] at lt
  have u := C.mass hl a b c
  have v := C.mass hl b a c.symm
  have t := sum_congr (s₁ := B.ends l) rfl (fun x hx => h.three ((h.valid.edge _ _ hl).2.1 hx))
  simp_rw [three_indices a b c,sum_insert (show p ∉ ({q,r} : Finset (Fin 3)) by simp [a,b]),sum_insert (show q ∉ ({r} : Finset (Fin 3)) by simp [c]),
    sum_singleton] at t
  rw [sum_add_distrib,sum_add_distrib,sum_const,(h.valid.edge _ _ hl).1] at t
  simp only [smul_eq_mul] at t
  omega

end Coloring
end TomarPencil.Board
