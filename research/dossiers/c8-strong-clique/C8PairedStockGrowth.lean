import C8PairedMaskBank

namespace C8Skeleton.ContactMask
open Ports Finset
open scoped BigOperators

def pairedTotal {k : ℕ} (g : Graph) (Δ : ℕ)
    (bank : List (Finset (Fin (2*k)))) : ℕ :=
  (insideCand (k := k) g).card +
    ∑ q : Fin k, max (pairRoom g Δ bank (pairEnd q false))
      (max (pairRoom g Δ bank (pairEnd q true)) (pairCross g bank q))

theorem pairRoom_grows {k : ℕ} (g : Graph) (D T : ℕ) (le : D ≤ T)
    (bank : List (Finset (Fin (2*k)))) (i : Fin (2*k)) :
    pairRoom g T bank i ≤ pairRoom g D bank i + (T-D) := by
  unfold pairRoom
  split <;> omega

theorem pairedTotal_grows {k : ℕ} (g : Graph) (D T : ℕ) (le : D ≤ T)
    (bank : List (Finset (Fin (2*k)))) :
    pairedTotal g T bank ≤ pairedTotal g D bank + k*(T-D) := by
  unfold pairedTotal
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ q : Fin k, (max (pairRoom g D bank (pairEnd q false))
        (max (pairRoom g D bank (pairEnd q true)) (pairCross g bank q)) + (T-D)) := by
      apply Finset.sum_le_sum
      intro q _
      refine max_le ?_ (max_le ?_ ?_)
      · exact (pairRoom_grows g D T le bank _).trans
          (Nat.add_le_add_right (le_max_left _ _) _)
      · exact (pairRoom_grows g D T le bank _).trans
          (Nat.add_le_add_right ((le_max_left _ _).trans (le_max_right _ _)) _)
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [Nat.mul_comm]

/-- At cap 2k, no later cap can admit new contact types, provided the
actual internal rows have degree strictly below 2k. -/
theorem pairedMaskBank_stable {k : ℕ} (g : Graph) (T : ℕ) (hT : 2*k ≤ T)
    (rows : ∀ i : Fin (2*k), rowCount g i < 2*k)
    (paths : List (ContactPath k)) :
    pairedMaskBank g T paths = pairedMaskBank g (2*k) paths := by
  unfold pairedMaskBank
  congr 1
  funext s
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have card : s.card ≤ 2*k := by simpa using Finset.card_le_univ s
  have ma (D : ℕ) (le : 2*k ≤ D) :
      maskPossible g D paths s ↔ noSelectedPath paths s = true := by
    exact ⟨fun h => h.2.2, fun h => ⟨card.trans le,fun i _ => (rows i).trans_le le,h⟩⟩
  rw [ma T hT, ma (2*k) (le_refl _)]

theorem cap_four_stable_stock (g : Graph) (T : ℕ) (hT : 8 ≤ T)
    (rows : ∀ i : Fin 8, rowCount (k := 4) g i < 8)
    (paths : List (ContactPath 4))
    (base : pairedTotal g 8 (pairedMaskBank g 8 paths) ≤ 35) :
    pairedTotal g T (pairedMaskBank g T paths) ≤ 7*T-21 := by
  rw [pairedMaskBank_stable g T hT rows paths]
  change pairedTotal g T (pairedMaskBank g 8 paths) ≤ 7*T-21
  have h := pairedTotal_grows g 8 T hT (pairedMaskBank g 8 paths)
  omega

#print axioms cap_four_stable_stock
end C8Skeleton.ContactMask
