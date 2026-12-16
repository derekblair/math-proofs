import MathProofs.TomarPencil.Neighbors

/-! Only the balanced profile and permutations of (0,1,2) can occur.
In each column there are between one and three entries equal to two. -/
namespace TomarPencil.Board
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L}
variable {x y : P} {U V : Finset P} {p : Fin 3}

namespace Sieved

theorem uses_part (h : B.Sieved) (p) (hu : U ∈ B.parts) :
    ∃ x ∈ U, 0 < degree (B.grid p) B.ends x := by
  by_contra! n
  have two : (B.parts.erase U).card = 2 := by rw [card_erase_of_mem hu,h.valid.three]
  obtain ⟨V,W,ne,e⟩ := card_eq_two.mp two
  have hv := mem_of_mem_erase (show V ∈ B.parts.erase U by rw [e]; simp)
  have hw := mem_of_mem_erase (show W ∈ B.parts.erase U by rw [e]; simp)
  apply h.free p V hv W hw ne
  intro l hl x hx
  obtain ⟨T,⟨ht,a⟩,_⟩ := h.valid.split x ((h.valid.edge _ l hl).2.1 hx)
  have k : T ≠ U := by
    rintro rfl
    have z := card_pos.mpr (show (B.incident x p).Nonempty from ⟨l,mem_filter.mpr ⟨hl,hx⟩⟩)
    exact (Nat.not_le.mpr z) (n _ a)
  have t := mem_erase.mpr ⟨k,ht⟩
  rw [e,mem_insert,mem_singleton] at t
  rcases t with rfl | rfl
  · exact mem_union_left _ a
  exact mem_union_right _ a

theorem bound (h : B.Sieved) (p) (hx : x ∈ B.Z) : B.deficit p x ≤ 2 := by
  by_contra! hh
  have k := h.degree_eq p x hx
  have none : (B.incident x p).card = 0 := show degree (B.grid p) B.ends x = 0 by omega
  obtain ⟨U,⟨hu,hx⟩,_⟩ := h.valid.split _ hx
  have vanish (z) (hz : z ∈ B.Z \ U) : B.deficit p z = 0 := by
    by_contra nz
    obtain ⟨l,hl,_⟩ := h.forced hu hx hz (p := p) (Or.inr (by omega))
    exact (Nat.ne_of_gt (card_pos.mpr ⟨l,hl⟩)) none
  have total := sum_sdiff (f := B.deficit p) (h.valid.part _ hu).2
  rw [sum_congr rfl vanish,sum_const_zero,zero_add,h.sum] at total
  obtain ⟨z,hz,v⟩ := h.uses_part p hu
  have lt : (∑ x ∈ U, B.deficit p x) < ∑ _ ∈ U, 3 := by
    have le (y) (hy : y ∈ U) := h.degree_eq p y ((h.valid.part _ hu).2 hy)
    have t := le z hz
    exact sum_lt_sum (fun y hy => by have := le y hy; omega) ⟨z,hz,by omega⟩
  rw [total,sum_const,(h.valid.part _ hu).1] at lt
  contradiction

theorem forced_limit (h : B.Sieved) (hu : U ∈ B.parts) (hx : x ∈ U) (p) :
    ((B.Z \ U).filter fun y => B.deficit p x + B.deficit p y = 0 ∨
      3 < B.deficit p x + B.deficit p y).card ≤ 3 - B.deficit p x := by
  let N := fun l => B.ends l ∩ (B.Z \ U)
  have sub : ((B.Z \ U).filter fun y => B.deficit p x + B.deficit p y = 0 ∨
      3 < B.deficit p x + B.deficit p y) ⊆ (B.incident x p).biUnion N := by
    intro y hy
    obtain ⟨hy,k⟩ := mem_filter.mp hy
    obtain ⟨l,hl,t⟩ := h.forced hu hx hy k
    exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨t,hy⟩⟩
  have le := le_trans (card_le_card sub) card_biUnion_le
  have hit (l) (hl : l ∈ B.incident x p) : (N l).card = 1 := h.valid.neighbor hu hx hl
  rw [sum_congr rfl hit,sum_const,smul_eq_mul,mul_one] at le
  have eq : (B.incident x p).card + B.deficit p x = 3 :=
    h.degree_eq p _ ((h.valid.part _ hu).2 hx)
  omega

end Sieved

def high (B : Board P L) (p) := B.Z.filter fun z => B.deficit p z = 2
def low (B : Board P L) (p) := B.Z.filter fun z => B.deficit p z = 0
def balanced (B : Board P L) := B.Z.filter fun z => ∀ p, B.deficit p z = 1

namespace Sieved

theorem high_outside (h : B.Sieved) (hu : U ∈ B.parts) (hx : x ∈ U)
    (t : x ∈ B.high p) : (B.high p \ U).card ≤ 1 := by
  have k := (mem_filter.mp t).2
  have lim := h.forced_limit hu hx p
  rw [k] at lim
  refine le_trans (card_le_card ?_) lim
  intro y hy
  obtain ⟨a,b⟩ := mem_sdiff.mp hy
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp a).1,b⟩,Or.inr (by rw [(mem_filter.mp a).2]; decide)⟩

theorem high_le (h : B.Sieved) (p) : (B.high p).card ≤ 3 := by
  by_cases z : (B.high p).Nonempty
  · obtain ⟨x,hx⟩ := z
    obtain ⟨U,⟨hu,a⟩,_⟩ := h.valid.split x (mem_filter.mp hx).1
    by_cases k : B.high p ⊆ U
    · exact le_trans (card_le_card k) (le_of_eq (h.valid.part _ hu).1)
    obtain ⟨y,hy,n⟩ := not_subset.mp k
    obtain ⟨V,⟨hv,b⟩,_⟩ := h.valid.split y (mem_filter.mp hy).1
    have sub : B.high p ∩ U ⊆ B.high p \ V := fun w hw =>
      mem_sdiff.mpr ⟨(mem_inter.mp hw).1,fun e =>
        n ((h.valid.apart_parts hv hu e (mem_inter.mp hw).2) ▸ b)⟩
    have l := h.high_outside hu a hx
    have m := le_trans (card_le_card sub) (h.high_outside hv b hy)
    have := card_sdiff_add_card_inter (B.high p) U
    omega
  simp [not_nonempty_iff_eq_empty.mp z]

theorem high_pos (h : B.Sieved) (p) : 0 < (B.high p).card := by
  by_contra! n
  have le (x) (hx : x ∈ B.Z) : B.deficit p x ≤ 1 := by
    have k := h.bound p hx
    by_contra! t
    have u := card_pos.mpr (show (B.high p).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩)
    omega
  have all (x) (hx : x ∈ B.Z) : B.deficit p x = 1 := by
    by_contra ne
    have lt : (∑ z ∈ B.Z, B.deficit p z) < ∑ _ ∈ B.Z, 1 :=
      sum_lt_sum le ⟨x,hx,lt_of_le_of_ne (le x hx) ne⟩
    rw [h.sum,sum_const,h.valid.zeros] at lt
    contradiction
  obtain ⟨q,_,ne⟩ := exists_mem_ne (show 1 < (univ : Finset (Fin 3)).card by simp) p
  have k := h.parity q p ne
  have e (x) (hx : x ∈ B.Z) : B.deficit q x * B.deficit p x = B.deficit q x := by rw [all x hx,mul_one]
  rw [sum_congr rfl e,h.sum] at k
  omega

theorem equal_extremes (h : B.Sieved) (p) : (B.low p).card = (B.high p).card := by
  have e (x) (hx : x ∈ B.Z) : B.deficit p x + (if B.deficit p x = 0 then 1 else 0) =
      1 + (if B.deficit p x = 2 then 1 else 0) := by
    have t := h.bound p hx
    split_ifs <;> omega
  have k := sum_congr rfl e
  rw [sum_add_distrib,sum_add_distrib,h.sum,← card_filter,← card_filter,sum_const,h.valid.zeros] at k
  simp at k
  exact k

theorem balanced_even (h : B.Sieved) : 2 ∣ B.balanced.card := by
  have e (x) (hx : x ∈ B.Z) :
      B.deficit 0 x * B.deficit 1 x = 2 * (B.deficit 0 x * B.deficit 1 x / 2) +
        if ∀ p, B.deficit p x = 1 then 1 else 0 := by
    have a := h.bound 0 hx
    have b := h.bound 1 hx
    have c := h.bound 2 hx
    have k := h.three hx
    simp only [show (∀ p, B.deficit p x = 1) ↔
        B.deficit 0 x = 1 ∧ B.deficit 1 x = 1 ∧ B.deficit 2 x = 1 by
      exact ⟨fun t => ⟨t 0,t 1,t 2⟩,fun t p => by fin_cases p; exact t.1; exact t.2.1; exact t.2.2⟩]
    rw [three_indices (p := 0) (q := 1) (r := 2) (by decide) (by decide) (by decide),
      sum_insert (by decide),sum_insert (by decide),sum_singleton] at k
    have s : B.deficit 0 x = 0 ∨ B.deficit 0 x = 1 ∨ B.deficit 0 x = 2 := by omega
    rcases s with r | r | r <;> rw [r] <;> split <;> omega
  have m := h.parity 0 1 (by decide)
  rw [sum_congr rfl e,sum_add_distrib,← mul_sum,← card_filter] at m
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp m

end Sieved
end TomarPencil.Board
