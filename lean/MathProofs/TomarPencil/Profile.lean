import MathProofs.TomarPencil.Subplane
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! Four closed subplanes through a point, with the six intersection lines distinct. -/
namespace TomarPencil
open Finset

variable {P L : Type*} [DecidableEq P] {A : Arc P L}

/-- The condition on triples away from the centre is equivalent to distinctness of
the six intersection lines, since two distinct lines through the centre meet only there. -/
structure Pencil (A : Arc P L) where
  o : P
  X : Fin 4 → Finset P
  plane : ∀ i, A.Closed (X i)
  centre : ∀ i, o ∈ X i
  shared : ∀ i j, i ≠ j → ∃ l ∈ A.pencil o, X i ∩ X j = A.block l
  distinct : ∀ p, p ≠ o → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    p ∈ X i → p ∈ X j → p ∉ X k

namespace Pencil
variable (D : Pencil A) {x : P} {l : L}

theorem centre_mem : D.o ∈ A.K := (D.plane 0).sub (D.centre 0)

def zeros := A.K \ (D.X 0 ∪ D.X 1 ∪ D.X 2 ∪ D.X 3)

theorem mem_zeros : x ∈ D.zeros ↔ x ∈ A.K ∧ ∀ i, x ∉ D.X i := by
  simp only [zeros, mem_sdiff, mem_union]
  constructor
  · rintro ⟨h,n⟩
    refine ⟨h, fun i => ?_⟩
    fin_cases i <;> simp_all
  · rintro ⟨h,n⟩
    simp [h,n]

theorem pair_size (i j : Fin 4) (h : i ≠ j) : (D.X i ∩ D.X j).card = 4 := by
  obtain ⟨l, hl,e⟩ := D.shared i j h
  rw [e, A.block_card (A.mem_pencil.mp hl).1]

theorem triple (i j k : Fin 4) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    D.X i ∩ D.X j ∩ D.X k = {D.o} := by
  ext p
  simp only [mem_inter, mem_singleton]
  exact ⟨fun ⟨⟨hi,hj⟩,hk⟩ => by
    by_contra hn
    exact D.distinct p hn i j k a b c hi hj hk,
    by rintro rfl; exact ⟨⟨D.centre i,D.centre j⟩,D.centre k⟩⟩

theorem zero_count : D.zeros.card = 9 := by
  have step (i j k : Fin 4) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
      ((D.X i ∪ D.X j) ∩ D.X k).card = 7 := by
    rw [union_inter_distrib_right]
    have t := card_union_add_card_inter (D.X i ∩ D.X k) (D.X j ∩ D.X k)
    rw [inter_assoc, ← inter_assoc (D.X k), inter_comm (D.X k) (D.X j),
      inter_assoc (D.X j), inter_self, ← inter_assoc, D.triple i j k a b c,
      card_singleton, D.pair_size i k b, D.pair_size j k c] at t
    omega
  have last : ((D.X 0 ∪ D.X 1 ∪ D.X 2) ∩ D.X 3).card = 10 := by
    rw [union_inter_distrib_right]
    have t := card_union_add_card_inter ((D.X 0 ∪ D.X 1) ∩ D.X 3) (D.X 2 ∩ D.X 3)
    have e : ((D.X 0 ∪ D.X 1) ∩ D.X 3) ∩ (D.X 2 ∩ D.X 3) = {D.o} := by
      rw [union_inter_distrib_right, union_inter_distrib_right]
      ext p
      simp only [mem_union, mem_inter, mem_singleton]
      have h := D.triple 0 3 2 (by decide) (by decide) (by decide)
      have h' := D.triple 1 3 2 (by decide) (by decide) (by decide)
      have u := Finset.ext_iff.mp h p
      have v := Finset.ext_iff.mp h' p
      simp only [mem_inter, mem_singleton] at u v
      have hp := D.centre 3
      grind
    rw [e, card_singleton, step 0 1 3 (by decide) (by decide) (by decide),
      D.pair_size 2 3 (by decide)] at t
    omega
  have t := card_union_add_card_inter (D.X 0) (D.X 1)
  have u := card_union_add_card_inter (D.X 0 ∪ D.X 1) (D.X 2)
  have v := card_union_add_card_inter (D.X 0 ∪ D.X 1 ∪ D.X 2) (D.X 3)
  rw [D.pair_size 0 1 (by decide), (D.plane 0).size, (D.plane 1).size] at t
  rw [step 0 1 2 (by decide) (by decide) (by decide), (D.plane 2).size] at u
  rw [last, (D.plane 3).size] at v
  unfold zeros
  rw [card_sdiff_of_subset (union_subset (union_subset (union_subset
    (D.plane 0).sub (D.plane 1).sub) (D.plane 2).sub) (D.plane 3).sub), A.size]
  omega

theorem off_pair (hl : l ∈ A.sec) (ho : D.o ∉ A.pts l) (i j : Fin 4) (hn : i ≠ j) :
    (A.pts l ∩ (D.X i ∩ D.X j)).card ≤ 1 := by
  obtain ⟨m, hm, e⟩ := D.shared i j hn
  obtain ⟨hs,hc⟩ := A.mem_pencil.mp hm
  have ne : l ≠ m := by rintro rfl; contradiction
  rw [e, card_le_one]
  intro a ha b hb
  simp only [mem_inter, Arc.mem_block] at ha hb
  exact (A.meet l hl m hs ne).unique ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩

end Pencil
end TomarPencil
