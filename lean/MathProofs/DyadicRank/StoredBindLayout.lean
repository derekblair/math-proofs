import MathProofs.DyadicRank.StoredBindOrder

/-! Before any auxiliary result is available its own slot is
scratch. The main formula starts above both completed rows. -/
namespace DyadicRank.StoredBind
open Finset Tape Tape.Formula
open StoredSynth (scratch)
variable {n k : ℕ} {I : Type}

def source (n k : ℕ) : I ⊕ Aux n → File I k :=
  Sum.elim Sum.inl (fun a => slot I k (index a))

theorem separated (i : I ⊕ Aux n) {t : ℕ} (ht : 2*n+1 ≤ t) (hk : t ≤ k) :
    source n k i ≠ slot I k t := by
  cases i with
  | inl j => simp [source,slot]
  | inr a => exact slot_ne I ((Nat.lt_succ_of_le (index_le a)).trans_le ht) hk

theorem stacked_sizes (f : Aux n → Formula I) :
    2*n + ∑ a, (f a).peak ≤ mass f := by
  have h := sum_le_sum (s := univ) (fun a _ => scratch (f a))
  have hc : Fintype.card (Aux n) = 2*n := by
    change Fintype.card (Bool × Fin n) = 2*n
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rw [sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul,Nat.mul_one,hc,add_comm] at h
  rw [mass_eq]
  exact h

theorem room (f : Aux n → Formula I) (g : Formula (I ⊕ Aux n)) :
    (∀ a, index a + (f a).peak ≤ g.size + mass f) ∧
      2*n+1 + g.peak ≤ g.size + mass f := by
  have hs := stacked_sizes f
  constructor
  · intro a
    have ha : (f a).peak ≤ ∑ b, (f b).peak :=
      single_le_sum (f := fun b => (f b).peak) (fun _ _ => Nat.zero_le _) (mem_univ a)
    exact ((Nat.add_le_add (index_le a) ha).trans hs).trans (Nat.le_add_left _ _)
  · have hg := scratch g
    omega

end DyadicRank.StoredBind
