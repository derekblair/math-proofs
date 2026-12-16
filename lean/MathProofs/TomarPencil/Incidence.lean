import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Fintype.Basic

/-!
Only the secants of the arc are needed. Points on them include the outside points.
In particular the resolution axioms need not be assumed separately.
-/
namespace TomarPencil
open Finset

variable {P L : Type*} [DecidableEq P]

/-- Restriction of an order-twelve plane to the secants of its maximal four-arc. -/
structure Arc (P L : Type*) [DecidableEq P] where
  K : Finset P
  sec : Finset L
  pts : L → Finset P
  size : K.card = 40
  length : ∀ l ∈ sec, (pts l).card = 13
  four : ∀ l ∈ sec, (pts l ∩ K).card = 4
  join : ∀ p ∈ K, ∀ q : P, p ≠ q → ∃! l, l ∈ sec ∧ p ∈ pts l ∧ q ∈ pts l
  meet : ∀ l ∈ sec, ∀ m ∈ sec, l ≠ m → ∃! p, p ∈ pts l ∧ p ∈ pts m

theorem unique_card {α : Type*} {s : Finset α} (h : ∃! i, i ∈ s) : s.card = 1 := by
  obtain ⟨i, hi, hu⟩ := h
  exact card_eq_one.mpr ⟨i, by ext x; simp only [mem_singleton]; exact ⟨hu x, fun e => e ▸ hi⟩⟩

theorem sum_hits {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (t : Finset β) (k : ℕ) (h : ∀ x ∈ t, ∃! a, a ∈ s ∧ x ∈ f a)
    (hk : ∀ a ∈ s, (f a ∩ t).card = k) : s.card * k = t.card := by
  calc
    _ = ∑ a ∈ s, (f a ∩ t).card := by
      simp [sum_congr rfl hk]
    _ = ∑ x ∈ t, (s.filter fun a => x ∈ f a).card := by
      simp_rw [inter_comm _ t, ← filter_mem_eq_inter, card_filter]
      rw [sum_comm]
    _ = _ := by
      have H (x) (hx : x ∈ t) : (s.filter fun a => x ∈ f a).card = 1 :=
        unique_card (by simp only [mem_filter]; exact h x hx)
      simp [sum_congr rfl H]

namespace Arc
variable (A : Arc P L) {p q : P} {l m : L}

def block (l : L) := A.pts l ∩ A.K
def pencil (p : P) := A.sec.filter fun l => p ∈ A.pts l

@[simp] theorem mem_block : p ∈ A.block l ↔ p ∈ A.pts l ∧ p ∈ A.K := mem_inter
@[simp] theorem mem_pencil : l ∈ A.pencil p ↔ l ∈ A.sec ∧ p ∈ A.pts l := mem_filter

theorem block_card (hl : l ∈ A.sec) : (A.block l).card = 4 := A.four _ hl

theorem pencil_hit (h : q ∈ A.K) (hn : q ≠ p) :
    ∃! l, l ∈ A.pencil p ∧ q ∈ A.pts l := by
  simpa only [mem_pencil, and_assoc, and_comm, and_left_comm] using A.join q h p hn

theorem pencil_out (hp : p ∉ A.K) : (A.pencil p).card = 10 := by
  have h := sum_hits (A.pencil p) A.pts A.K 4
    (fun q hq => A.pencil_hit hq (by rintro rfl; contradiction))
    (fun l hl => A.four _ (A.mem_pencil.mp hl).1)
  rw [A.size] at h
  omega

theorem pencil_in (hp : p ∈ A.K) : (A.pencil p).card = 13 := by
  have h := sum_hits (A.pencil p) A.pts (A.K.erase p) 3
    (fun q hq => A.pencil_hit (mem_erase.mp hq).2 (mem_erase.mp hq).1)
    (by
      intro l hl
      obtain ⟨h, hpl⟩ := A.mem_pencil.mp hl
      rw [inter_erase, card_erase_of_mem (mem_inter.mpr ⟨hpl,hp⟩), A.four l h])
  rw [card_erase_of_mem hp, A.size] at h
  omega

/-- Any two disjoint arc blocks are together in exactly one outside pencil. -/
theorem common_row (hl : l ∈ A.sec) (hm : m ∈ A.sec)
    (hd : Disjoint (A.block l) (A.block m)) :
    ∃! p, p ∉ A.K ∧ l ∈ A.pencil p ∧ m ∈ A.pencil p := by
  have ne : l ≠ m := by
    rintro rfl
    have z := disjoint_self.mp hd
    have h := A.block_card hl
    simp [z] at h
  obtain ⟨x, ⟨hxl,hxm⟩, u⟩ := A.meet l hl m hm ne
  refine ⟨x, ⟨?_, A.mem_pencil.mpr ⟨hl,hxl⟩, A.mem_pencil.mpr ⟨hm,hxm⟩⟩, ?_⟩
  · intro hx
    exact disjoint_left.mp hd (A.mem_block.mpr ⟨hxl,hx⟩) (A.mem_block.mpr ⟨hxm,hx⟩)
  · rintro y ⟨_,a,b⟩
    exact u y ⟨(A.mem_pencil.mp a).2,(A.mem_pencil.mp b).2⟩

theorem row_disjoint (hp : p ∉ A.K) (hl : l ∈ A.pencil p) (hm : m ∈ A.pencil p)
    (ne : l ≠ m) : Disjoint (A.block l) (A.block m) := by
  rw [disjoint_left]
  intro q hq hr
  obtain ⟨hs,hpl⟩ := A.mem_pencil.mp hl
  obtain ⟨ht,hpm⟩ := A.mem_pencil.mp hm
  obtain ⟨hq, hk⟩ := A.mem_block.mp hq
  have e := (A.meet l hs m ht ne).unique ⟨hq,(A.mem_block.mp hr).1⟩ ⟨hpl,hpm⟩
  exact hp (e ▸ hk)

end Arc
end TomarPencil
