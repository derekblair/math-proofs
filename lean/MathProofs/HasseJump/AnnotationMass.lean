import MathProofs.HasseJump.AnnotationIndex
import MathProofs.HasseJump.SlotPackedIndex

/-! # Intermediate multiplicities and the highest occupied column -/

namespace HasseJump.Clique.Verifier
open Finset
open scoped Classical

/-- All the rows together count at most one contribution per bit
string, even before applying the root tests. -/
theorem Block.Correct.mass {A : Type} {b : Block A} {s : Sheet A} (h : b.Correct s)
    (p : List Bool) : (b.query p).eval (fun _ => 1) ≤ 2 ^ b.width := by
  let code := fun x : List Bool × A => Binary.value x.1
  have inj : Set.InjOn code ↑s := by
    intro x hx y hy e
    exact h.unique hx hy (Slots.Packed.same_word ((h.len x hx).trans (h.len y hy).symm) e)
  have sub : s.image code ⊆ range (2 ^ b.width) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have less := Binary.low_lt x.1 b.width
    rw [Binary.low,List.take_of_length_le (h.len x hx).le] at less
    exact mem_range.mpr less
  rw [h.eval]
  calc
    _ ≤ ∑ _x ∈ s, (1 : ℕ) := by
      apply sum_le_sum
      intro x _
      split <;> simp
    _ = (s.image code).card := by rw [card_image_of_injOn inj,sum_const,smul_eq_mul,mul_one]
    _ ≤ _ := (card_le_card sub).trans_eq (card_range _)

namespace Counter
variable {V K : Type} [DecidableEq K] [Fintype K] {ks : List K} {t : Term V K}

theorem multiplicity (all : ∀ i, i ∈ ks) (p : List Bool)
    {y : Row K} (stored : y ∈ ((table ks t).query p).keys) :
    ((table ks t).query p).count y ≤ 2 ^ (table ks t).width := by
  have mass := (table_correct all t).mass p
  simp only [Bins.eval,mul_one] at mass
  exact (single_le_sum (f := ((table ks t).query p).count) (fun _ _ => Nat.zero_le _) stored).trans mass

variable [Fintype V]

noncomputable def best (ks : List K) (t : Term V K) :=
  ((range (Fintype.card V + 1)).filter fun j => 0 < count ks t [] j).sup id

variable [DecidableEq V] {D : V → V → Prop} {lt : V → V → Prop}
  [DecidableRel lt] [IsStrictOrder V lt]

theorem positive (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (j : ℕ) :
    0 < count ks t [] j ↔ ∃ S, Feasible (coversB lt) S ∧ cardRel S = j := by
  rw [count_eq term reach all,card_pos]
  simp [Finset.Nonempty,family]

theorem best_eq (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) : best ks t = maxBumps (R := lt) univ := by
  unfold best
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    obtain ⟨S,ok,e⟩ := (positive term reach all j).mp (mem_filter.mp hj).2
    exact e.ge.trans (cardRel_le_maxBumps ok)
  · have bound : maxBumps (R := lt) univ < Fintype.card V + 1 := by
      have m := maxBumps_le_card_sub (R := lt) (univ : Finset V)
      rw [card_univ] at m
      omega
    exact Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr bound,
      (positive term reach all _).mpr (exists_feasible_of_maxBumps (lt := lt))⟩)

end Counter
end HasseJump.Clique.Verifier
