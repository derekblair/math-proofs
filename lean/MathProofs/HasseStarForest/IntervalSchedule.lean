import MathProofs.HasseStarForest.IntervalResidue
import MathProofs.HasseStarForest.ChainFactors

namespace HasseStarForest.IntervalGrouping
open Finset ChainFactors BoundedChain OrderedIntegral
noncomputable section
open scoped Classical

abbrev Column (K : ℕ) := Option (Fin K) ⊕ Fin K
def width (K : ℕ) := Fintype.card (Column K)
theorem width_eq (K : ℕ) : width K = K + 1 + K := by simp [width, Column]

variable {K : ℕ}
def slot (t : Fin K) : Column K → Slot K
  | .inl j => (t,j)
  | .inr i => (i,some t)

variable {E : Type} [Fintype E] (src : E → Fin K) (dst : E → Option (Fin K))
  (d : E → ℕ) (D : Fin K → ℕ)

def charge (t : Fin K) : Column K → ℕ → ℕ
  | .inl j, a => a + if j = none then 1 + D t else 0
  | .inr i, a => mass src dst d (i,some t) - a

theorem row_sum (h : Slot K → ℕ) (t : Fin K) :
    ∑ j, charge src dst d D t j (h (slot t j)) = 1 + exponent src dst d D h t := by
  have start : (∑ i : Slot K, if i.1 = t then h i else 0) = ∑ j, h (t,j) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp
  have finish : (∑ i : Slot K, if i.2 = some t then mass src dst d i - h i else 0) =
      ∑ i, (mass src dst d (i,some t) - h (i,some t)) := by
    rw [Fintype.sum_prod_type]
    simp
  rw [Fintype.sum_sum_type, exponent]
  simp only [contribution, sum_add_distrib, start, finish, charge, slot]
  simp
  omega

/-- The cap occupies position zero in the optional endpoint index. -/
def columnIndex (k : ℕ) : Column k ≃ Fin (width k) :=
  (Equiv.sumCongr (finSuccEquiv k).symm (Equiv.refl (Fin k))).trans
    (finSumFinEquiv.trans (finCongr (width_eq k).symm))

def slotIndex (k : ℕ) : Slot k ≃ Fin (k * (k + 1)) :=
  (Equiv.prodCongr (Equiv.refl (Fin k)) (finSuccEquiv k).symm).trans finProdFinEquiv

/-- Slot tests, register tests and additions occupy successive ranges. -/
def factorIndex (k : ℕ) : Factor (Slot k) (k * width k) ≃ Fin (5*k^2 + 3*k + 1) :=
  let m := k * width k
  let vars := (Equiv.sumCongr (slotIndex k) (Equiv.refl (Fin (m+1)))).trans finSumFinEquiv
  (Equiv.sumCongr vars (Equiv.refl (Fin m))).trans
    (finSumFinEquiv.trans (finCongr (by dsimp [m]; rw [width_eq]; ring)))

def cell (i : Fin (K * width K)) : Fin K × Column K :=
  let z : Fin K × Fin (width K) := finProdFinEquiv.symm i
  (z.1, (columnIndex K).symm z.2)

def lookup (i : Fin (K * width K)) := slot (cell i).1 (cell i).2

def cost (i a : ℕ) : ℕ :=
  if hi : i < K * width K then
    charge src dst d D (cell (K := K) ⟨i,hi⟩).1 (cell (K := K) ⟨i,hi⟩).2 a
  else 0

theorem factor_count :
    Fintype.card (Factor (Slot K) (K * width K)) = 5*K^2 + 3*K + 1 := by
  simp [Factor, Var, Slot, width_eq]
  ring

variable {n : ℕ} (x : Slot K → Fin (n+1))

theorem block_sum (t : Fin K) :
    (∑ j ∈ range (width K), cost src dst d D (width K * t.val + j)
      (input lookup x (width K * t.val + j))) =
      1 + exponent src dst d D (fun s => (x s).val) t := by
  rw [← row_sum, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (columnIndex K).symm]
  refine sum_congr rfl fun j _ => ?_
  let i : Fin (K * width K) := finProdFinEquiv (t,j)
  have hi : i.val = width K * t.val + j.val := Nat.add_comm _ _
  rw [← hi]
  simp only [cost, input, dite_eq_left (show i.val < K * width K from i.isLt), Fin.eta, lookup, cell]
  rw [show finProdFinEquiv.symm i = (t,j) from Equiv.symm_apply_apply _ _]

theorem prefix_blocks (b : ℕ) (hb : b ≤ K) :
    partialSum 0 (cost src dst d D) (input lookup x) (width K * b) =
      b + ∑ t : Fin K, if t.val < b then exponent src dst d D (fun s => (x s).val) t else 0 := by
  induction b with
  | zero => simp [partialSum]
  | succ b ih =>
    specialize ih (by omega)
    unfold partialSum at ih ⊢
    rw [Nat.mul_succ, sum_range_add, ← Nat.add_assoc, ih, block_sum src dst d D x ⟨b,hb⟩]
    let f := exponent src dst d D (fun s => (x s).val)
    have step (t : Fin K) : (if t.val < b + 1 then f t else 0) =
        (if t.val < b then f t else 0) + if t = ⟨b,hb⟩ then f t else 0 := by
      simp only [Fin.ext_iff]
      split_ifs <;> omega
    change _ = b + 1 + ∑ t : Fin K, if t.val < b + 1 then f t else 0
    simp_rw [step, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ite_true]
    unfold f
    omega

theorem registers (hx : ∀ i, (x i).val ≤ mass src dst d i)
    (hn : K + ((∑ t, D t) + ∑ e, d e) ≤ n) :
    ∃! q : Fin (K * width K + 1) → Fin (n+1),
      Tests 0 (cost src dst d D) (input lookup x) q := by
  rw [unique_iff]
  conv_lhs => arg 4; rw [Nat.mul_comm]
  rw [prefix_blocks src dst d D x K le_rfl]
  simp only [Fin.isLt, ite_true]
  exact le_trans (Nat.add_le_add_left (exponent_bound src dst d D _ hx) K) hn

theorem register_value (q : Fin (K * width K + 1) → Fin (n+1))
    (hq : Tests 0 (cost src dst d D) (input lookup x) q) (t : Fin K) :
    (q ⟨width K * (t.val + 1), Nat.lt_succ_of_le
      ((Nat.mul_le_mul_left _ t.isLt).trans_eq (Nat.mul_comm _ _))⟩).val =
      t.val + 1 + prefixSum (exponent src dst d D (fun s => (x s).val)) t := by
  rw [(spec _ _ _ _).mp hq]
  dsimp only
  rw [prefix_blocks src dst d D x _ t.isLt, prefixSum, ← sum_filter]
  congr 2
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def, Nat.lt_succ_iff]

end
end HasseStarForest.IntervalGrouping
