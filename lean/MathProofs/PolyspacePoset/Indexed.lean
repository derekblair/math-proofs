import MathProofs.PolyspacePoset.Output
import MathProofs.PolyspacePoset.Bits

/-! Input consists of n numbered points and the full strict-order bit
matrix. Proofs of the input promise have no runtime content. Relabelling
an arbitrary poset uses the same indices for rows and columns. -/

namespace PolyspacePoset.Machine

open Finset

structure Matrix (n : ℕ) where
  bits : Vector (Vector Bool n) n
  irrefl : ∀ i : Fin n, bits[i][i] = false
  trans : ∀ i j k : Fin n, bits[i][j] = true → bits[j][k] = true → bits[i][k] = true

variable {n : ℕ} (p : Matrix n)

structure Point (p : Matrix n) where
  index : Fin n
  deriving DecidableEq

instance : PartialOrder (Point p) where
  le a b := a = b ∨ p.bits[a.index][b.index] = true
  lt a b := p.bits[a.index][b.index] = true
  le_refl _ := Or.inl rfl
  le_trans a b c h g := by
    rcases h with rfl | h
    · exact g
    rcases g with rfl | g
    · exact Or.inr h
    exact Or.inr (p.trans _ _ _ h g)
  le_antisymm a b h g := by
    rcases h with h | h
    · exact h
    rcases g with g | g
    · exact g.symm
    have := p.trans _ _ _ h g
    rw [p.irrefl] at this; contradiction
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h,?_⟩
      rintro (rfl | g)
      · rw [p.irrefl] at h; contradiction
      have := p.trans _ _ _ h g
      rw [p.irrefl] at this; contradiction
    · rintro ⟨rfl | h,g⟩
      · exact False.elim (g (Or.inl rfl))
      exact h

instance : DecidableLT (Point p) := fun a b =>
  inferInstanceAs (Decidable (p.bits[a.index][b.index] = true))

def numbered : List (Point p) := (List.finRange n).map Point.mk

theorem numbered_nodup : (numbered p).Nodup :=
  (List.nodup_finRange n).map (by intro i j e; exact congrArg Point.index e)

theorem numbered_card : (numbered p).toFinset.card = n := by
  rw [List.toFinset_card_of_nodup (numbered_nodup p)]
  simp [numbered]

theorem numbered_all (x : Point p) : x ∈ (numbered p).toFinset :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨x.index,List.mem_finRange _,rfl⟩)

def mask (S : Finset (Point p)) : Vector Bool n :=
  Vector.ofFn fun i => decide (Point.mk i ∈ S)

theorem mask_bit (S : Finset (Point p)) (x : Point p) :
    (mask p S)[x.index] = true ↔ x ∈ S := by simp [mask]

theorem mask_difference (S T : Finset (Point p)) (x : Point p) :
    (mask p (S \ T))[x.index] = true ↔
    (mask p S)[x.index] = true ∧ (mask p T)[x.index] ≠ true := by rw [mask_bit,mask_bit,mem_sdiff,ne_eq,mask_bit]

theorem mask_early (R A : Finset (Point p)) (x : Point p) :
    (mask p (early R A))[x.index] = true ↔
    (mask p A)[x.index] = true ∧ ∀ j : Fin n, (mask p R)[j] = true →
      p.bits[j][x.index] ≠ true := by
  rw [mask_bit,mask_bit,mem_early]
  constructor
  · exact fun h => ⟨h.1,fun j hj => h.2 ⟨j⟩ ((mask_bit p R ⟨j⟩).mp hj)⟩
  · exact fun h => ⟨h.1,fun y hy => h.2 y.index ((mask_bit p R y).mpr hy)⟩

theorem numbered_scan {β : Type} (Q : Finset (Point p)) (d : ℕ)
    (step : Finset (Point p) → β → β) (b : β) :
    let probeBit := fun x y : Point p => p.bits[x.index][y.index]
    let u := scan (probeStep probeBit Q d step)
      ((numbered p).filter (· ∈ Q)) ∅ (b,0)
    u.1 = sweep (numbered p) Q d step b ∧ u.2 ≤ 2^Q.card * n^2 := by
  have h := matrix_sweep (Q := Q) (lt := fun x y => p.bits[x.index][y.index])
    (fun _ _ => Iff.rfl) (numbered_nodup p) d step b
  have sub : Q ⊆ (numbered p).toFinset := fun x _ => numbered_all p x
  exact ⟨h.1,h.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((card_le_card sub).trans (numbered_card p).le) _))⟩

end PolyspacePoset.Machine
