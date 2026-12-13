import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open Finset

namespace Erdos940

/-- A positive integer is `r`-full if every prime dividing it does so to at least
the `r`-th power. -/
def IsRFull (r n : ℕ) : Prop :=
  0 < n ∧ ∀ p, p.Prime → p ∣ n → p ^ r ∣ n

theorem isRFull_pow {r L t : ℕ} (ht : 0 < t) (hL : r ≤ L) : IsRFull r (t ^ L) := by
  refine ⟨Nat.pow_pos ht, fun p hp hdvd => ?_⟩
  have hpt : p ∣ t := hp.dvd_of_dvd_pow hdvd
  exact dvd_trans (pow_dvd_pow p hL) (pow_dvd_pow_of_dvd hpt L)

theorem isRFull_mul_pow {r d x : ℕ} (hd : IsRFull r d) (hx : 0 < x) :
    IsRFull r (d * x ^ r) := by
  refine ⟨Nat.mul_pos hd.1 (Nat.pow_pos hx), fun p hp hdvd => ?_⟩
  rcases hp.dvd_mul.mp hdvd with hpd | hpx
  · exact dvd_mul_of_dvd_left (hd.2 p hp hpd) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpx) r) _

/-- The finite set of ordered `r`-tuples of positive `r`-full integers whose sum is
at most `X` and congruent to `a` modulo `M`. -/
noncomputable def orderedRFullFinset (r X a M : ℕ) : Finset (Fin r → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin r => Finset.Icc 1 X).filter fun x =>
    (∀ j, IsRFull r (x j)) ∧ (∑ j, x j) ≤ X ∧ (∑ j, x j) ≡ a [MOD M]

theorem mem_orderedRFullFinset {r X a M : ℕ} {x : Fin r → ℕ} :
    x ∈ orderedRFullFinset r X a M ↔
      (∀ j, IsRFull r (x j)) ∧ (∑ j, x j) ≤ X ∧ (∑ j, x j) ≡ a [MOD M] := by
  classical
  simp only [orderedRFullFinset, mem_filter, Fintype.mem_piFinset, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hfull, hsum, _⟩ j
  refine ⟨(hfull j).1, ?_⟩
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hsum

/-- `orderedRFullCount r X a M` is `T_r(X; a, M)`, the number of ordered `r`-tuples
of positive `r`-full integers with sum `≤ X` and sum `≡ a (mod M)`. -/
noncomputable def orderedRFullCount (r X a M : ℕ) : ℕ :=
  (orderedRFullFinset r X a M).card

/-- `solCount r d a M` counts residue vectors `x : Fin r → Fin M` solving
`∑ j, d j * (x j)^r ≡ a [MOD M]`. -/
def solCount (r : ℕ) (d : Fin r → ℕ) (a M : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin r → Fin M =>
    (∑ j, d j * (x j).val ^ r) ≡ a [MOD M]).card

theorem solCount_eq_zmod (r : ℕ) (d : Fin r → ℕ) (a M : ℕ) [NeZero M] :
    solCount r d a M =
      (Finset.univ.filter fun x : Fin r → ZMod M =>
        (∑ j, (d j : ZMod M) * (x j) ^ r) = (a : ZMod M)).card := by
  classical
  let e1 : Fin M ≃ ZMod M :=
    { toFun := fun x => (x.val : ZMod M)
      invFun := fun y => ⟨y.val, y.val_lt⟩
      left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
      right_inv := fun y => ZMod.natCast_zmod_val y }
  let e : (Fin r → Fin M) ≃ (Fin r → ZMod M) := Equiv.piCongrRight fun _ => e1
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have hcast : (∑ j, (d j : ZMod M) * (e x j) ^ r) =
        ((∑ j, d j * (x j).val ^ r : ℕ) : ZMod M) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [e, e1]
    rw [hcast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hx
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hcast : ((∑ j, d j * (e.symm y j).val ^ r : ℕ) : ZMod M) = (a : ZMod M) := by
      rw [Nat.cast_sum]
      have heq : (∑ j, ((d j * (e.symm y j).val ^ r : ℕ) : ZMod M)) =
          ∑ j, (d j : ZMod M) * (y j) ^ r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [e, e1]
      exact heq.trans hy
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast

end Erdos940
