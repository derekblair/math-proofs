import MathProofs.C19StripRepair.Graph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset

namespace C19StripRepair

/-! ### Kernel-reducible exact certificate engine for `FACE-COVERS` and `OBBT-CERTS` -/

/-- Depth-5 binary tree storing 21 rows, each packing 19 base-64 weights (0..63). -/
inductive RowTree where
  | leaf (v : ℕ)
  | node (l r : RowTree)

/-- Lookup row `a` in a `RowTree` (depth 5, O(5) kernel steps). -/
def getRow (t : RowTree) (a : ℕ) : ℕ :=
  match t with
  | .leaf v => v
  | .node l r =>
    if a % 2 = 0 then getRow l (a / 2) else getRow r (a / 2)

/-- Lookup cell `(a, b)` in a `RowTree` (6-bit packed entry `< 64`). -/
def getCell (t : RowTree) (a b : ℕ) : ℕ :=
  (getRow t a / 64 ^ b) % 64

/-- Sum of `t` over the 8 boxes containing point `(a, b)` on the `21 × 19` torus. -/
def boxSumAt (t : RowTree) (a b : ℕ) : ℕ :=
  let r0 := getRow t a
  let r1 := getRow t ((a + 20) % 21)
  let r2 := getRow t ((a + 19) % 21)
  let r3 := getRow t ((a + 18) % 21)
  let p0 := 64 ^ b
  let p1 := 64 ^ ((b + 18) % 19)
  (r0 / p0) % 64 + (r0 / p1) % 64 +
  (r1 / p0) % 64 + (r1 / p1) % 64 +
  (r2 / p0) % 64 + (r2 / p1) % 64 +
  (r3 / p0) % 64 + (r3 / p1) % 64

/-- Sum of all `21 × 19` cell weights stored in `t`. -/
def sumRow19 (row : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => (row / 64 ^ b) % 64 + sumRow19 row b

def sumGrid21 (t : RowTree) : ℕ → ℕ
  | 0 => 0
  | a + 1 => sumRow19 (getRow t a) 19 + sumGrid21 t a

def totalWeight (t : RowTree) : ℕ := sumGrid21 t 21

/-! #### Equivalence of fast `RowTree` computations with `Finset.univ` sums -/

private theorem sumRow19_eq (row : ℕ) (k : ℕ) (hk : k ≤ 19) :
    sumRow19 row k = ∑ b : Fin 19, if b.val < k then (row / 64 ^ b.val) % 64 else 0 := by
  induction k with
  | zero => simp [sumRow19]
  | succ k ih =>
    rw [sumRow19, ih (by omega)]
    let b0 : Fin 19 := ⟨k, hk⟩
    conv_rhs => rw [← Finset.add_sum_erase _ _ (mem_univ b0)]
    have h0 : (if b0.val < k + 1 then (row / 64 ^ b0.val) % 64 else 0) =
        (row / 64 ^ k) % 64 := by simp [b0]
    rw [h0]
    refine congrArg (((row / 64 ^ k) % 64) + ·) ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ b0)]
    have h0' : (if b0.val < k then (row / 64 ^ b0.val) % 64 else 0) = 0 := by simp [b0]
    rw [h0', zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b.val ≠ k := fun h => (mem_erase.mp hb).1 (Fin.ext h)
    have hiff : b.val < k + 1 ↔ b.val < k := by omega
    simp [hiff]

private theorem sumGrid21_eq (t : RowTree) (k : ℕ) (hk : k ≤ 21) :
    sumGrid21 t k = ∑ a : Fin 21, if a.val < k then ∑ b : Fin 19, getCell t a.val b.val else 0 := by
  induction k with
  | zero => simp [sumGrid21]
  | succ k ih =>
    rw [sumGrid21, ih (by omega)]
    have hrow : sumRow19 (getRow t k) 19 = ∑ b : Fin 19, getCell t k b.val := by
      rw [sumRow19_eq _ 19 le_rfl]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [b.isLt, getCell]
    rw [hrow]
    let a0 : Fin 21 := ⟨k, hk⟩
    conv_rhs => rw [← Finset.add_sum_erase _ _ (mem_univ a0)]
    have h0 : (if a0.val < k + 1 then ∑ b : Fin 19, getCell t a0.val b.val else 0) =
        ∑ b : Fin 19, getCell t k b.val := by simp [a0]
    rw [h0]
    refine congrArg ((∑ b : Fin 19, getCell t k b.val) + ·) ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ a0)]
    have h0' : (if a0.val < k then ∑ b : Fin 19, getCell t a0.val b.val else 0) = 0 := by
      simp [a0]
    rw [h0', zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : a.val ≠ k := fun h => (mem_erase.mp ha).1 (Fin.ext h)
    have hiff : a.val < k + 1 ↔ a.val < k := by omega
    simp [hiff]

theorem totalWeight_eq_sum (t : RowTree) :
    totalWeight t = ∑ q : Fin 21 × Fin 19, getCell t q.1.val q.2.val := by
  unfold totalWeight
  rw [sumGrid21_eq t 21 le_rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [a.isLt]

private theorem mod21_lt4_iff (a x : Fin 21) :
    (a.val + 21 - x.val) % 21 < 4 ↔
      x.val = a.val ∨ x.val = (a.val + 20) % 21 ∨
      x.val = (a.val + 19) % 21 ∨ x.val = (a.val + 18) % 21 := by
  revert a x
  decide

private theorem mod19_lt2_iff (b t : Fin 19) :
    (b.val + 19 - t.val) % 19 < 2 ↔
      t.val = b.val ∨ t.val = (b.val + 18) % 19 := by
  revert b t
  decide

private theorem mod21_four_nodup (a : Fin 21) :
    a.val ≠ (a.val + 20) % 21 ∧ a.val ≠ (a.val + 19) % 21 ∧ a.val ≠ (a.val + 18) % 21 ∧
    (a.val + 20) % 21 ≠ (a.val + 19) % 21 ∧ (a.val + 20) % 21 ≠ (a.val + 18) % 21 ∧
    (a.val + 19) % 21 ≠ (a.val + 18) % 21 := by
  revert a
  decide

private theorem mod19_two_ne (b : Fin 19) :
    b.val ≠ (b.val + 18) % 19 := by
  revert b
  decide

theorem boxSumAt_eq_sum (t : RowTree) (p : Fin 21 × Fin 19) :
    boxSumAt t p.1.val p.2.val =
      ∑ q : Fin 21 × Fin 19, if boxContains q.1 q.2 p then getCell t q.1.val q.2.val else 0 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin 21,
      (∑ y : Fin 19, if boxContains x y p then getCell t x.val y.val else 0) =
      if (p.1.val + 21 - x.val) % 21 < 4 then
        getCell t x.val p.2.val + getCell t x.val ((p.2.val + 18) % 19)
      else 0 := by
    intro x
    by_cases hx : (p.1.val + 21 - x.val) % 21 < 4
    · simp only [hx, ite_true]
      let y0 : Fin 19 := p.2
      let y1 : Fin 19 := ⟨(p.2.val + 18) % 19, Nat.mod_lt _ (by decide)⟩
      have hy01 : y0 ≠ y1 := fun h => mod19_two_ne p.2 (congrArg Fin.val h)
      rw [← Finset.add_sum_erase _ _ (mem_univ y0)]
      have hy1_mem : y1 ∈ Finset.univ.erase y0 := mem_erase.mpr ⟨hy01.symm, mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hy1_mem]
      have hrest : (∑ y ∈ (Finset.univ.erase y0).erase y1,
          if boxContains x y p then getCell t x.val y.val else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne1 : y.val ≠ (p.2.val + 18) % 19 := fun h => (mem_erase.mp hy).1 (Fin.ext h)
        have hne0 : y.val ≠ p.2.val := fun h => (mem_erase.mp (mem_erase.mp hy).2).1 (Fin.ext h)
        have hnot : ¬ (p.2.val + 19 - y.val) % 19 < 2 := by
          rw [mod19_lt2_iff]; tauto
        simp [boxContains, hnot]
      have hy0_ok : boxContains x y0 p = true := by
        simp only [boxContains, decide_eq_true_eq]
        exact ⟨hx, (mod19_lt2_iff p.2 y0).2 (Or.inl rfl)⟩
      have hy1_ok : boxContains x y1 p = true := by
        simp only [boxContains, decide_eq_true_eq]
        exact ⟨hx, (mod19_lt2_iff p.2 y1).2 (Or.inr rfl)⟩
      rw [hrest, add_zero, hy0_ok, hy1_ok]
      simp [y0, y1]
    · simp only [hx, ite_false]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [boxContains, hx]
  simp_rw [hinner]
  let x0 : Fin 21 := p.1
  let x1 : Fin 21 := ⟨(p.1.val + 20) % 21, Nat.mod_lt _ (by decide)⟩
  let x2 : Fin 21 := ⟨(p.1.val + 19) % 21, Nat.mod_lt _ (by decide)⟩
  let x3 : Fin 21 := ⟨(p.1.val + 18) % 21, Nat.mod_lt _ (by decide)⟩
  have hnd := mod21_four_nodup p.1
  have h01 : x0 ≠ x1 := fun h => hnd.1 (congrArg Fin.val h)
  have h02 : x0 ≠ x2 := fun h => hnd.2.1 (congrArg Fin.val h)
  have h03 : x0 ≠ x3 := fun h => hnd.2.2.1 (congrArg Fin.val h)
  have h12 : x1 ≠ x2 := fun h => hnd.2.2.2.1 (congrArg Fin.val h)
  have h13 : x1 ≠ x3 := fun h => hnd.2.2.2.2.1 (congrArg Fin.val h)
  have h23 : x2 ≠ x3 := fun h => hnd.2.2.2.2.2 (congrArg Fin.val h)
  rw [← Finset.add_sum_erase _ _ (mem_univ x0)]
  rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨h01.symm, mem_univ x1⟩)]
  rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨h12.symm, mem_erase.mpr ⟨h02.symm, mem_univ x2⟩⟩)]
  rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h13.symm, mem_erase.mpr ⟨h03.symm, mem_univ x3⟩⟩⟩)]
  have hrest : (∑ x ∈ (((Finset.univ.erase x0).erase x1).erase x2).erase x3,
      if (p.1.val + 21 - x.val) % 21 < 4 then
        getCell t x.val p.2.val + getCell t x.val ((p.2.val + 18) % 19)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hn3 : x.val ≠ (p.1.val + 18) % 21 := fun h => (mem_erase.mp hx).1 (Fin.ext h)
    have hn2 : x.val ≠ (p.1.val + 19) % 21 := fun h => (mem_erase.mp (mem_erase.mp hx).2).1 (Fin.ext h)
    have hn1 : x.val ≠ (p.1.val + 20) % 21 := fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).1 (Fin.ext h)
    have hn0 : x.val ≠ p.1.val := fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2).1 (Fin.ext h)
    have hnot : ¬ (p.1.val + 21 - x.val) % 21 < 4 := by
      rw [mod21_lt4_iff]; tauto
    simp [hnot]
  have hx0 : (p.1.val + 21 - x0.val) % 21 < 4 := (mod21_lt4_iff p.1 x0).2 (Or.inl rfl)
  have hx1 : (p.1.val + 21 - x1.val) % 21 < 4 := (mod21_lt4_iff p.1 x1).2 (Or.inr (Or.inl rfl))
  have hx2 : (p.1.val + 21 - x2.val) % 21 < 4 := (mod21_lt4_iff p.1 x2).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hx3 : (p.1.val + 21 - x3.val) % 21 < 4 := (mod21_lt4_iff p.1 x3).2 (Or.inr (Or.inr (Or.inr rfl)))
  rw [hrest, add_zero]
  simp only [hx0, hx1, hx2, hx3, ite_true, boxSumAt, getCell, x0, x1, x2, x3]
  ring

/-- Fundamental double-counting identity for any `RowTree` weight assignment `t`
and any multiplicity vector `n : Fin 21 × Fin 19 → ℕ`. -/
theorem double_count_rowTree (t : RowTree) (n : Fin 21 × Fin 19 → ℕ) :
    (∑ q : Fin 21 × Fin 19, getCell t q.1.val q.2.val * boxLoad n q.1 q.2) =
      ∑ p : Fin 21 × Fin 19, n p * boxSumAt t p.1.val p.2.val := by
  have hL : (∑ q : Fin 21 × Fin 19, getCell t q.1.val q.2.val * boxLoad n q.1 q.2) =
      ∑ q : Fin 21 × Fin 19, ∑ p : Fin 21 × Fin 19,
        if boxContains q.1 q.2 p then getCell t q.1.val q.2.val * n p else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold boxLoad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [boxSumAt_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring

/-! #### Cover soundness (`FACE-COVERS` double-counting deduction) -/

/-- Exact double-counting slack identity for a cover `(t, D)` at target total `201`. -/
theorem cover_slack_identity {t : RowTree} {D : ℕ} {n : Fin 21 × Fin 19 → ℕ}
    (hsupp : ∀ p, inK p = false → n p = 0)
    (hload : ∀ q : Fin 21 × Fin 19, boxLoad n q.1 q.2 ≤ 5)
    (htot : (∑ p : Fin 21 × Fin 19, n p) = 201)
    (hcov : ∀ p : Fin 21 × Fin 19, inK p = true → D ≤ boxSumAt t p.1.val p.2.val) :
    (∑ q : Fin 21 × Fin 19, getCell t q.1.val q.2.val * (5 - boxLoad n q.1 q.2)) +
      (∑ p : Fin 21 × Fin 19, if inK p then n p * (boxSumAt t p.1.val p.2.val - D) else 0) +
      201 * D = 5 * totalWeight t := by
  have h1 : (∑ q : Fin 21 × Fin 19, getCell t q.1.val q.2.val * (5 - boxLoad n q.1 q.2)) +
      (∑ q : Fin 21 × Fin 19, getCell t q.1.val q.2.val * boxLoad n q.1 q.2) =
      5 * totalWeight t := by
    rw [← Finset.sum_add_distrib, totalWeight_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hle := hload q
    rw [← mul_add, Nat.sub_add_cancel hle, mul_comm]
  have h2 : (∑ p : Fin 21 × Fin 19, if inK p then n p * (boxSumAt t p.1.val p.2.val - D) else 0) +
      201 * D = ∑ p : Fin 21 × Fin 19, n p * boxSumAt t p.1.val p.2.val := by
    have htotD : 201 * D = ∑ p : Fin 21 × Fin 19, if inK p then n p * D else 0 := by
      rw [← htot, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases hk : inK p
      · simp [hsupp p hk]
      · simp
    rw [htotD, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases hk : inK p
    · simp [hsupp p hk]
    · simp only [ite_true, ← mul_add, Nat.sub_add_cancel (hcov p hk)]
  have hdc := double_count_rowTree t n
  omega

/-- If a cover `(t, D)` has `boxSumAt t p - D > 5 * W - 201 * D` at `p ∈ K`, then `n p = 0`. -/
theorem cover_forces_zero {t : RowTree} {D : ℕ} {n : Fin 21 × Fin 19 → ℕ}
    (hsupp : ∀ p, inK p = false → n p = 0)
    (hload : ∀ q : Fin 21 × Fin 19, boxLoad n q.1 q.2 ≤ 5)
    (htot : (∑ p : Fin 21 × Fin 19, n p) = 201)
    (hcov : ∀ p : Fin 21 × Fin 19, inK p = true → D ≤ boxSumAt t p.1.val p.2.val)
    {p : Fin 21 × Fin 19} (hpK : inK p = true)
    (hexceed : 5 * totalWeight t - 201 * D < boxSumAt t p.1.val p.2.val - D) :
    n p = 0 := by
  have hid := cover_slack_identity hsupp hload htot hcov
  have hterm : n p * (boxSumAt t p.1.val p.2.val - D) ≤
      ∑ u : Fin 21 × Fin 19, if inK u then n u * (boxSumAt t u.1.val u.2.val - D) else 0 := by
    have h1 := Finset.single_le_sum (s := Finset.univ)
      (f := fun u : Fin 21 × Fin 19 => if inK u then n u * (boxSumAt t u.1.val u.2.val - D) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ p)
    simp only [hpK, ite_true] at h1
    exact h1
  by_contra hne
  have hge1 : 1 ≤ n p := Nat.pos_of_ne_zero hne
  have hmul : boxSumAt t p.1.val p.2.val - D ≤ n p * (boxSumAt t p.1.val p.2.val - D) := by
    simpa using Nat.mul_le_mul_right (boxSumAt t p.1.val p.2.val - D) hge1
  omega

/-- If a cover `(t, D)` has weight `getCell t q > 5 * W - 201 * D` at box `q`, then `boxLoad n q = 5`. -/
theorem cover_forces_sat {t : RowTree} {D : ℕ} {n : Fin 21 × Fin 19 → ℕ}
    (hsupp : ∀ p, inK p = false → n p = 0)
    (hload : ∀ q : Fin 21 × Fin 19, boxLoad n q.1 q.2 ≤ 5)
    (htot : (∑ p : Fin 21 × Fin 19, n p) = 201)
    (hcov : ∀ p : Fin 21 × Fin 19, inK p = true → D ≤ boxSumAt t p.1.val p.2.val)
    {q : Fin 21 × Fin 19}
    (hexceed : 5 * totalWeight t - 201 * D < getCell t q.1.val q.2.val) :
    boxLoad n q.1 q.2 = 5 := by
  have hid := cover_slack_identity hsupp hload htot hcov
  have hterm : getCell t q.1.val q.2.val * (5 - boxLoad n q.1 q.2) ≤
      ∑ u : Fin 21 × Fin 19, getCell t u.1.val u.2.val * (5 - boxLoad n u.1 u.2) :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun u : Fin 21 × Fin 19 => getCell t u.1.val u.2.val * (5 - boxLoad n u.1 u.2))
      (fun _ _ => Nat.zero_le _) (mem_univ q)
  have hle5 := hload q
  by_contra hne
  have hge1 : 1 ≤ 5 - boxLoad n q.1 q.2 := by omega
  have hmul : getCell t q.1.val q.2.val ≤ getCell t q.1.val q.2.val * (5 - boxLoad n q.1 q.2) := by
    simpa using Nat.mul_le_mul_left (getCell t q.1.val q.2.val) hge1
  omega

/-! #### Computable cover checker (O(21 × 19) per cover in kernel) -/

def checkCoverRow (t : RowTree) (D a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    let p : Fin 21 × Fin 19 := (⟨a % 21, Nat.mod_lt _ (by decide)⟩, ⟨b % 19, Nat.mod_lt _ (by decide)⟩)
    ((!inK p) || decide (D ≤ boxSumAt t a b)) && checkCoverRow t D a b

def checkCoverGrid (t : RowTree) (D : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 => checkCoverRow t D a 19 && checkCoverGrid t D a

def checkCover (t : RowTree) (D : ℕ) : Bool :=
  checkCoverGrid t D 21

private theorem checkCoverRow_sound {t : RowTree} {D a k : ℕ} (ha : a < 21) (hk : k ≤ 19)
    (h : checkCoverRow t D a k = true) :
    ∀ b : Fin 19, b.val < k → inK (⟨a, ha⟩, b) = true → D ≤ boxSumAt t a b.val := by
  induction k with
  | zero => intro b hb; omega
  | succ k ih =>
    simp only [checkCoverRow, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    intro b hb hbK
    by_cases hlt : b.val < k
    · exact ih (by omega) h.2 b hlt hbK
    · have hbk : b.val = k := by omega
      have hpeq : ((⟨a % 21, Nat.mod_lt _ (by decide)⟩, ⟨k % 19, Nat.mod_lt _ (by decide)⟩) :
          Fin 21 × Fin 19) = (⟨a, ha⟩, b) := by
        apply Prod.ext
        · exact Fin.ext (Nat.mod_eq_of_lt ha)
        · exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega : k < 19), hbk])
      rw [hpeq, hbK] at h
      rcases h.1 with hfalse | hok
      · cases hfalse
      · rwa [hbk]

private theorem checkCoverGrid_sound {t : RowTree} {D k : ℕ} (hk : k ≤ 21)
    (h : checkCoverGrid t D k = true) :
    ∀ a : Fin 21, a.val < k → ∀ b : Fin 19, inK (a, b) = true → D ≤ boxSumAt t a.val b.val := by
  induction k with
  | zero => intro a ha; omega
  | succ k ih =>
    simp only [checkCoverGrid, Bool.and_eq_true] at h
    intro a ha b hbK
    by_cases hlt : a.val < k
    · exact ih (by omega) h.2 a hlt b hbK
    · have hak : a.val = k := by omega
      have haeq : a = ⟨k, hk⟩ := Fin.ext hak
      rw [haeq] at hbK ⊢
      exact checkCoverRow_sound hk le_rfl h.1 b b.isLt hbK

theorem checkCover_sound {t : RowTree} {D : ℕ} (h : checkCover t D = true) :
    ∀ p : Fin 21 × Fin 19, inK p = true → D ≤ boxSumAt t p.1.val p.2.val :=
  fun p hp => checkCoverGrid_sound le_rfl h p.1 p.1.isLt p.2 hp

/-! #### Computable cover-family verifier for forced zeros and saturated boxes -/

/-- Check that every cover in `covers` is valid. -/
def checkAllCovers (covers : List (ℕ × RowTree)) : Bool :=
  covers.all fun c => checkCover c.2 c.1

/-- Check that point `(a, b)` is forced zero by at least one cover in `covers`. -/
def isForcedZeroByCovers (covers : List (ℕ × RowTree)) (a b : ℕ) : Bool :=
  covers.any fun c =>
    let D := c.1
    let t := c.2
    let slack := 5 * totalWeight t - 201 * D
    decide (slack < boxSumAt t a b - D)

/-- Check that every entry marked `1` in `forbTree` lies in `K` and is forced zero by `covers`. -/
def checkForbRow (covers : List (ℕ × RowTree)) (forbTree : RowTree) (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    let p : Fin 21 × Fin 19 := (⟨a % 21, Nat.mod_lt _ (by decide)⟩, ⟨b % 19, Nat.mod_lt _ (by decide)⟩)
    (decide (getCell forbTree a b = 0) || (inK p && isForcedZeroByCovers covers a b)) &&
      checkForbRow covers forbTree a b

def checkForbGrid (covers : List (ℕ × RowTree)) (forbTree : RowTree) : ℕ → Bool
  | 0 => true
  | a + 1 => checkForbRow covers forbTree a 19 && checkForbGrid covers forbTree a

def checkForbTree (covers : List (ℕ × RowTree)) (forbTree : RowTree) : Bool :=
  checkForbGrid covers forbTree 21

/-- Check that box `q` is forced saturated (`boxLoad = 5`) by at least one cover in `covers`. -/
def isForcedSatByCovers (covers : List (ℕ × RowTree)) (q : Fin 21 × Fin 19) : Bool :=
  covers.any fun c =>
    let D := c.1
    let t := c.2
    let slack := 5 * totalWeight t - 201 * D
    decide (slack < getCell t q.1.val q.2.val)

theorem checkForbTree_sound {covers : List (ℕ × RowTree)} {forbTree : RowTree}
    {n : Fin 21 × Fin 19 → ℕ}
    (hsupp : ∀ p, inK p = false → n p = 0)
    (hload : ∀ q : Fin 21 × Fin 19, boxLoad n q.1 q.2 ≤ 5)
    (htot : (∑ p : Fin 21 × Fin 19, n p) = 201)
    (hcovs : checkAllCovers covers = true)
    (hforb : checkForbTree covers forbTree = true)
    (p : Fin 21 × Fin 19) (hp : getCell forbTree p.1.val p.2.val ≠ 0) :
    n p = 0 := by
  have hall : ∀ c ∈ covers, checkCover c.2 c.1 = true := by
    simpa [checkAllCovers, List.all_eq_true] using hcovs
  have hrow_sound : ∀ (a k : ℕ) (ha : a < 21) (hk : k ≤ 19),
      checkForbRow covers forbTree a k = true →
      ∀ b : Fin 19, b.val < k → getCell forbTree a b.val ≠ 0 →
        inK (⟨a, ha⟩, b) = true ∧ isForcedZeroByCovers covers a b.val = true := by
    intro a k ha hk
    induction k with
    | zero => intro _ b hb; omega
    | succ k ih =>
      intro hr b hb hne
      simp only [checkForbRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
      by_cases hlt : b.val < k
      · exact ih (by omega) hr.2 b hlt hne
      · have hbk : b.val = k := by omega
        have hpeq : ((⟨a % 21, Nat.mod_lt _ (by decide)⟩, ⟨k % 19, Nat.mod_lt _ (by decide)⟩) :
            Fin 21 × Fin 19) = (⟨a, ha⟩, b) := by
          apply Prod.ext
          · exact Fin.ext (Nat.mod_eq_of_lt ha)
          · exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega : k < 19), hbk])
        rw [hpeq] at hr
        rcases hr.1 with hzero | hok
        · rw [hbk] at hne; exact (hne hzero).elim
        · rw [hbk]; exact hok
  have hgrid_sound : ∀ (k : ℕ) (hk : k ≤ 21),
      checkForbGrid covers forbTree k = true →
      ∀ a : Fin 21, a.val < k → ∀ b : Fin 19, getCell forbTree a.val b.val ≠ 0 →
        inK (a, b) = true ∧ isForcedZeroByCovers covers a.val b.val = true := by
    intro k hk
    induction k with
    | zero => intro _ a ha; omega
    | succ k ih =>
      intro hg a ha b hne
      simp only [checkForbGrid, Bool.and_eq_true] at hg
      by_cases hlt : a.val < k
      · exact ih (by omega) hg.2 a hlt b hne
      · have hak : a.val = k := by omega
        have haeq : a = ⟨k, hk⟩ := Fin.ext hak
        rw [haeq] at hne ⊢
        exact hrow_sound k 19 hk le_rfl hg.1 b b.isLt hne
  obtain ⟨hpK, hforced⟩ := hgrid_sound 21 le_rfl hforb p.1 p.1.isLt p.2 hp
  simp only [isForcedZeroByCovers, List.any_eq_true, decide_eq_true_eq] at hforced
  obtain ⟨⟨D, t⟩, hc_mem, hexceed⟩ := hforced
  exact cover_forces_zero hsupp hload htot (checkCover_sound (hall ⟨D, t⟩ hc_mem)) hpK hexceed

theorem isForcedSatByCovers_sound {covers : List (ℕ × RowTree)}
    {n : Fin 21 × Fin 19 → ℕ}
    (hsupp : ∀ p, inK p = false → n p = 0)
    (hload : ∀ q : Fin 21 × Fin 19, boxLoad n q.1 q.2 ≤ 5)
    (htot : (∑ p : Fin 21 × Fin 19, n p) = 201)
    (hcovs : checkAllCovers covers = true)
    {q : Fin 21 × Fin 19} (hsat : isForcedSatByCovers covers q = true) :
    boxLoad n q.1 q.2 = 5 := by
  have hall : ∀ c ∈ covers, checkCover c.2 c.1 = true := by
    simpa [checkAllCovers, List.all_eq_true] using hcovs
  simp only [isForcedSatByCovers, List.any_eq_true, decide_eq_true_eq] at hsat
  obtain ⟨⟨D, t⟩, hc_mem, hexceed⟩ := hsat
  exact cover_forces_sat hsupp hload htot (checkCover_sound (hall ⟨D, t⟩ hc_mem)) hexceed

/-! #### Exact OBBT linear-combination + integer-rounding engine -/

/-- A single-coordinate linear cut `sign * n(pt) ≤ rhs` (`sign ∈ {-1, 1}`). -/
structure CoordCut where
  pt : Fin 21 × Fin 19
  sign : ℤ
  rhs : ℤ

/-- An exact OBBT certificate using:
- `lam`: nonpositive multipliers `-getCell lam q ≤ 0` on physical boxes `boxLoad n q ≤ 5`,
- `cutMults`: pairs `(cut, w)` with `w : ℕ` (multiplier `-w ≤ 0`) on previously proved `CoordCut`s,
- `eqMults`: pairs `(q, μ)` on previously proved saturated boxes `boxLoad n q = 5`,
- `muTot`: multiplier on `∑ p, n p = 201`,
- `denom`: positive integer denominator `D > 0`,
- `targetPt`, `targetSign` (`-1`, `0`, or `1`), and `claimedBound` (integer bound `c` when `sign ≠ 0`). -/
structure OBBTCert where
  lam : RowTree
  cutMults : List (ℕ × ℕ)
  eqMults : List (Fin 21 × Fin 19 × ℤ)
  muTot : ℤ
  denom : ℤ
  targetPt : Fin 21 × Fin 19
  targetSign : ℤ
  claimedBound : ℤ

/-- Evaluate the LHS coefficient `V(p)` of an OBBT certificate at point `p = (a, b)`. -/
def obbtCoeffAt (priorCuts : List CoordCut) (c : OBBTCert) (p : Fin 21 × Fin 19) : ℤ :=
  -(boxSumAt c.lam p.1.val p.2.val : ℤ) +
  (c.cutMults.foldl (fun acc ⟨idx, w⟩ =>
    match priorCuts[idx]? with
    | some cut => if cut.pt == p then acc - (w : ℤ) * cut.sign else acc
    | none => acc) 0) +
  (c.eqMults.foldl (fun acc ⟨x, t, μ⟩ =>
    if boxContains x t p then acc + μ else acc) 0) +
  c.muTot

/-- Evaluate the RHS score of an OBBT certificate. -/
def obbtScore (priorCuts : List CoordCut) (c : OBBTCert) : ℤ :=
  -5 * (totalWeight c.lam : ℤ) +
  (c.cutMults.foldl (fun acc ⟨idx, w⟩ =>
    match priorCuts[idx]? with
    | some cut => acc - (w : ℤ) * cut.rhs
    | none => acc) 0) +
  (c.eqMults.foldl (fun acc ⟨_, _, μ⟩ => acc + 5 * μ) 0) +
  201 * c.muTot

def checkOBBTRow (forbTree : RowTree) (priorCuts : List CoordCut) (c : OBBTCert) (a : ℕ) :
    ℕ → Bool
  | 0 => true
  | b + 1 =>
    let p : Fin 21 × Fin 19 := (⟨a % 21, Nat.mod_lt _ (by decide)⟩, ⟨b % 19, Nat.mod_lt _ (by decide)⟩)
    let rhs : ℤ := if p == c.targetPt then c.denom * c.targetSign else 0
    ((!inK p) || decide (getCell forbTree a b ≠ 0) ||
      decide (obbtCoeffAt priorCuts c p ≤ rhs)) &&
      checkOBBTRow forbTree priorCuts c a b

def checkOBBTGrid (forbTree : RowTree) (priorCuts : List CoordCut) (c : OBBTCert) : ℕ → Bool
  | 0 => true
  | a + 1 => checkOBBTRow forbTree priorCuts c a 19 && checkOBBTGrid forbTree priorCuts c a

def checkOBBTCert (forbTree : RowTree) (priorCuts : List CoordCut) (c : OBBTCert) : Bool :=
  decide (0 < c.denom) &&
  (c.cutMults.all fun ⟨idx, _⟩ => decide (idx < priorCuts.length)) &&
  checkOBBTGrid forbTree priorCuts c 21 &&
  (if c.targetSign == 0 then
     decide (0 < obbtScore priorCuts c)
   else
     decide (c.denom * (c.claimedBound - 1) < obbtScore priorCuts c))

private theorem checkOBBTGrid_sound {forbTree : RowTree} {priorCuts : List CoordCut}
    {c : OBBTCert} (h : checkOBBTGrid forbTree priorCuts c 21 = true) :
    ∀ p : Fin 21 × Fin 19, inK p = true → getCell forbTree p.1.val p.2.val = 0 →
      obbtCoeffAt priorCuts c p ≤ if p = c.targetPt then c.denom * c.targetSign else 0 := by
  have hrow : ∀ (a k : ℕ) (ha : a < 21) (hk : k ≤ 19),
      checkOBBTRow forbTree priorCuts c a k = true →
      ∀ b : Fin 19, b.val < k → inK (⟨a, ha⟩, b) = true → getCell forbTree a b.val = 0 →
        obbtCoeffAt priorCuts c (⟨a, ha⟩, b) ≤
          if (⟨a, ha⟩, b) = c.targetPt then c.denom * c.targetSign else 0 := by
    intro a k ha hk
    induction k with
    | zero => intro _ b hb; omega
    | succ k ih =>
      intro hr b hb hbK hnz
      simp only [checkOBBTRow, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hr
      by_cases hlt : b.val < k
      · exact ih (by omega) hr.2 b hlt hbK hnz
      · have hbk : b.val = k := by omega
        have hpeq : ((⟨a % 21, Nat.mod_lt _ (by decide)⟩, ⟨k % 19, Nat.mod_lt _ (by decide)⟩) :
            Fin 21 × Fin 19) = (⟨a, ha⟩, b) := by
          apply Prod.ext
          · exact Fin.ext (Nat.mod_eq_of_lt ha)
          · exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega : k < 19), hbk])
        rw [hpeq, hbK] at hr
        rcases hr.1 with (hfalse | hne0) | hok
        · cases hfalse
        · rw [hbk] at hnz; exact (hne0 hnz).elim
        · simpa [beq_iff_eq] using hok
  have hgrid : ∀ (k : ℕ) (hk : k ≤ 21),
      checkOBBTGrid forbTree priorCuts c k = true →
      ∀ a : Fin 21, a.val < k → ∀ b : Fin 19, inK (a, b) = true →
        getCell forbTree a.val b.val = 0 →
        obbtCoeffAt priorCuts c (a, b) ≤
          if (a, b) = c.targetPt then c.denom * c.targetSign else 0 := by
    intro k hk
    induction k with
    | zero => intro _ a ha; omega
    | succ k ih =>
      intro hg a ha b hbK hnz
      simp only [checkOBBTGrid, Bool.and_eq_true] at hg
      by_cases hlt : a.val < k
      · exact ih (by omega) hg.2 a hlt b hbK hnz
      · have hak : a.val = k := by omega
        have haeq : a = ⟨k, hk⟩ := Fin.ext hak
        rw [haeq] at hbK hnz ⊢
        exact hrow k 19 hk le_rfl hg.1 b b.isLt hbK hnz
  intro p hpK hnz
  exact hgrid 21 le_rfl h p.1 p.1.isLt p.2 hpK hnz

private theorem foldl_cut_sum (priorCuts : List CoordCut) (n : Fin 21 × Fin 19 → ℕ)
    (l : List (ℕ × ℕ)) (initS : ℤ) (initF : Fin 21 × Fin 19 → ℤ)
    (hinit : initS ≤ ∑ p : Fin 21 × Fin 19, (n p : ℤ) * initF p)
    (hcuts : ∀ cut ∈ priorCuts, cut.sign * (n cut.pt : ℤ) ≤ cut.rhs) :
    (l.foldl (fun acc ⟨idx, w⟩ =>
      match priorCuts[idx]? with
      | some cut => acc - (w : ℤ) * cut.rhs
      | none => acc) initS) ≤
    ∑ p : Fin 21 × Fin 19, (n p : ℤ) *
      (l.foldl (fun acc ⟨idx, w⟩ =>
        match priorCuts[idx]? with
        | some cut => if cut.pt == p then acc - (w : ℤ) * cut.sign else acc
        | none => acc) (initF p)) := by
  -- Notice `foldl` on the function `p ↦ ...` equals pointwise foldl!
  have hpoint : ∀ (L : List (ℕ × ℕ)) (g : Fin 21 × Fin 19 → ℤ) (p : Fin 21 × Fin 19),
      L.foldl (fun (f : Fin 21 × Fin 19 → ℤ) ⟨idx, w⟩ =>
        fun u => match priorCuts[idx]? with
          | some cut => if cut.pt == u then f u - (w : ℤ) * cut.sign else f u
          | none => f u) g p =
      L.foldl (fun acc ⟨idx, w⟩ =>
        match priorCuts[idx]? with
        | some cut => if cut.pt == p then acc - (w : ℤ) * cut.sign else acc
        | none => acc) (g p) := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons hd tl ih => intro g p; exact ih _ p
  simp_rw [← hpoint]
  induction l generalizing initS initF with
  | nil => exact hinit
  | cons hd tl ih =>
    rcases hd with ⟨idx, w⟩
    apply ih
    cases hget : priorCuts[idx]? with
    | none =>
      simp only [hget]
      exact hinit
    | some cut =>
      have hcut_mem : cut ∈ priorCuts := List.mem_of_getElem? hget
      have hcut := hcuts cut hcut_mem
      have hstep :
          (∑ p : Fin 21 × Fin 19, (n p : ℤ) *
            (if cut.pt == p then initF p - (w : ℤ) * cut.sign else initF p)) =
          (∑ p : Fin 21 × Fin 19, (n p : ℤ) * initF p) -
            (w : ℤ) * (cut.sign * (n cut.pt : ℤ)) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ cut.pt),
          ← Finset.add_sum_erase Finset.univ (fun p => (n p : ℤ) * initF p) (mem_univ cut.pt)]
        have hrest : (∑ p ∈ Finset.univ.erase cut.pt,
            (n p : ℤ) * (if cut.pt == p then initF p - (w : ℤ) * cut.sign else initF p)) =
            ∑ p ∈ Finset.univ.erase cut.pt, (n p : ℤ) * initF p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hne : (cut.pt == p) = false := beq_false_of_ne (mem_erase.mp hp).1.symm
          simp [hne]
        rw [hrest, beq_self_eq_true]
        simp only [ite_true]
        ring
      simp only [hget]
      rw [hstep]
      have hw : (0 : ℤ) ≤ (w : ℤ) := Int.natCast_nonneg w
      have hmul : (w : ℤ) * (cut.sign * (n cut.pt : ℤ)) ≤ (w : ℤ) * cut.rhs :=
        mul_le_mul_of_nonneg_left hcut hw
      linarith

private theorem foldl_eq_sum (n : Fin 21 × Fin 19 → ℕ)
    (l : List (Fin 21 × Fin 19 × ℤ)) (initS : ℤ) (initF : Fin 21 × Fin 19 → ℤ)
    (hinit : initS = ∑ p : Fin 21 × Fin 19, (n p : ℤ) * initF p)
    (heqs : ∀ e ∈ l, boxLoad n e.1 e.2.1 = 5) :
    (l.foldl (fun acc ⟨_, _, μ⟩ => acc + 5 * μ) initS) =
    ∑ p : Fin 21 × Fin 19, (n p : ℤ) *
      (l.foldl (fun acc ⟨x, t, μ⟩ => if boxContains x t p then acc + μ else acc) (initF p)) := by
  have hpoint : ∀ (L : List (Fin 21 × Fin 19 × ℤ)) (g : Fin 21 × Fin 19 → ℤ) (p : Fin 21 × Fin 19),
      L.foldl (fun (f : Fin 21 × Fin 19 → ℤ) ⟨x, t, μ⟩ =>
        fun u => if boxContains x t u then f u + μ else f u) g p =
      L.foldl (fun acc ⟨x, t, μ⟩ => if boxContains x t p then acc + μ else acc) (g p) := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons hd tl ih => intro g p; exact ih _ p
  simp_rw [← hpoint]
  induction l generalizing initS initF with
  | nil => exact hinit
  | cons hd tl ih =>
    rcases hd with ⟨x, t, μ⟩
    apply ih
    · have hload5 : (boxLoad n x t : ℤ) = 5 := by exact_mod_cast heqs ⟨x, t, μ⟩ (by simp)
      have hstep :
          (∑ p : Fin 21 × Fin 19, (n p : ℤ) * (if boxContains x t p then initF p + μ else initF p)) =
          (∑ p : Fin 21 × Fin 19, (n p : ℤ) * initF p) + (boxLoad n x t : ℤ) * μ := by
        unfold boxLoad
        rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        cases boxContains x t p
        · simp
        · simp; ring
      rw [hstep, ← hinit, hload5]
    · exact fun e he => heqs e (by simp [he])

/-- Core OBBT inequality: if `c` passes `checkOBBTCert`, then
`obbtScore priorCuts c ≤ c.denom * (c.targetSign * n(c.targetPt))`. -/
theorem obbt_main_ineq {forbTree : RowTree} {priorCuts : List CoordCut} {c : OBBTCert}
    {n : Fin 21 × Fin 19 → ℕ}
    (hsupp : ∀ p, inK p = false → n p = 0)
    (hforb : ∀ p, getCell forbTree p.1.val p.2.val ≠ 0 → n p = 0)
    (hload : ∀ q : Fin 21 × Fin 19, boxLoad n q.1 q.2 ≤ 5)
    (htot : (∑ p : Fin 21 × Fin 19, n p) = 201)
    (hcuts : ∀ cut ∈ priorCuts, cut.sign * (n cut.pt : ℤ) ≤ cut.rhs)
    (heqs : ∀ e ∈ c.eqMults, boxLoad n e.1 e.2.1 = 5)
    (hcheck : checkOBBTGrid forbTree priorCuts c 21 = true) :
    obbtScore priorCuts c ≤ c.denom * (c.targetSign * (n c.targetPt : ℤ)) := by
  -- Step 1: obbtScore ≤ ∑ p, n p * obbtCoeffAt priorCuts c p
  have h1_box : -5 * (totalWeight c.lam : ℤ) ≤
      ∑ p : Fin 21 × Fin 19, (n p : ℤ) * (-(boxSumAt c.lam p.1.val p.2.val : ℤ)) := by
    have hdc : (∑ q : Fin 21 × Fin 19, (getCell c.lam q.1.val q.2.val : ℤ) * (boxLoad n q.1 q.2 : ℤ)) =
        ∑ p : Fin 21 × Fin 19, (n p : ℤ) * (boxSumAt c.lam p.1.val p.2.val : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (double_count_rowTree c.lam n)
      simpa only [Nat.cast_sum, Nat.cast_mul] using h
    have hle5 : (∑ q : Fin 21 × Fin 19, (getCell c.lam q.1.val q.2.val : ℤ) * (boxLoad n q.1 q.2 : ℤ)) ≤
        5 * (totalWeight c.lam : ℤ) := by
      rw [totalWeight_eq_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have hq : (boxLoad n q.1 q.2 : ℤ) ≤ 5 := by exact_mod_cast hload q
      have hw : (0 : ℤ) ≤ (getCell c.lam q.1.val q.2.val : ℤ) := Int.natCast_nonneg _
      nlinarith
    have hneg : (∑ p : Fin 21 × Fin 19, (n p : ℤ) * (-(boxSumAt c.lam p.1.val p.2.val : ℤ))) =
        -(∑ p : Fin 21 × Fin 19, (n p : ℤ) * (boxSumAt c.lam p.1.val p.2.val : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have h2_cuts := foldl_cut_sum priorCuts n c.cutMults 0 (fun _ => 0) (by simp) hcuts
  have h3_eqs := foldl_eq_sum n c.eqMults 0 (fun _ => 0) (by simp) heqs
  have h4_tot : 201 * c.muTot = ∑ p : Fin 21 × Fin 19, (n p : ℤ) * c.muTot := by
    rw [← Finset.sum_mul]
    have htotZ : (∑ p : Fin 21 × Fin 19, (n p : ℤ)) = 201 := by exact_mod_cast htot
    rw [htotZ]
  have hscore_le : obbtScore priorCuts c ≤
      ∑ p : Fin 21 × Fin 19, (n p : ℤ) * obbtCoeffAt priorCuts c p := by
    unfold obbtScore obbtCoeffAt
    have hsplit : (∑ p : Fin 21 × Fin 19, (n p : ℤ) *
        (-(boxSumAt c.lam p.1.val p.2.val : ℤ) +
          c.cutMults.foldl (fun acc ⟨idx, w⟩ =>
            match priorCuts[idx]? with
            | some cut => if cut.pt == p then acc - (w : ℤ) * cut.sign else acc
            | none => acc) 0 +
          c.eqMults.foldl (fun acc ⟨x, t, μ⟩ => if boxContains x t p then acc + μ else acc) 0 +
          c.muTot)) =
        (∑ p : Fin 21 × Fin 19, (n p : ℤ) * (-(boxSumAt c.lam p.1.val p.2.val : ℤ))) +
        (∑ p : Fin 21 × Fin 19, (n p : ℤ) *
          c.cutMults.foldl (fun acc ⟨idx, w⟩ =>
            match priorCuts[idx]? with
            | some cut => if cut.pt == p then acc - (w : ℤ) * cut.sign else acc
            | none => acc) 0) +
        (∑ p : Fin 21 × Fin 19, (n p : ℤ) *
          c.eqMults.foldl (fun acc ⟨x, t, μ⟩ => if boxContains x t p then acc + μ else acc) 0) +
        (∑ p : Fin 21 × Fin 19, (n p : ℤ) * c.muTot) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    linarith
  -- Step 2: ∑ p, n p * obbtCoeffAt ≤ D * targetSign * n(targetPt)
  have hgrid := checkOBBTGrid_sound hcheck
  have hupper : (∑ p : Fin 21 × Fin 19, (n p : ℤ) * obbtCoeffAt priorCuts c p) ≤
      c.denom * (c.targetSign * (n c.targetPt : ℤ)) := by
    have hrhs_eq : c.denom * (c.targetSign * (n c.targetPt : ℤ)) =
        ∑ p : Fin 21 × Fin 19, (n p : ℤ) *
          (if p = c.targetPt then c.denom * c.targetSign else 0) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ c.targetPt)]
      have hrest : (∑ p ∈ Finset.univ.erase c.targetPt,
          (n p : ℤ) * (if p = c.targetPt then c.denom * c.targetSign else 0)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp [(mem_erase.mp hp).1]
      rw [hrest, add_zero]
      simp only [ite_true]
      ring
    rw [hrhs_eq]
    refine Finset.sum_le_sum fun p _ => ?_
    cases hpK : inK p
    · simp [hsupp p hpK]
    · by_cases hfb : getCell forbTree p.1.val p.2.val = 0
      · exact mul_le_mul_of_nonneg_left (hgrid p hpK hfb) (Int.natCast_nonneg _)
      · simp [hforb p hfb]
  exact hscore_le.trans hupper

/-- Resulting new cut appended when `c.targetSign ≠ 0`. -/
def obbtNextCut (c : OBBTCert) : CoordCut :=
  { pt := c.targetPt, sign := -c.targetSign, rhs := -c.claimedBound }

/-- Verify an entire chain of OBBT certificates ending in a `targetSign = 0` contradiction. -/
def checkOBBTChain (forbTree : RowTree) : List CoordCut → List OBBTCert → Bool
  | _, [] => false
  | priorCuts, [finalCert] =>
    (finalCert.targetSign == 0) && checkOBBTCert forbTree priorCuts finalCert
  | priorCuts, c :: rest =>
    (c.targetSign != 0) && checkOBBTCert forbTree priorCuts c &&
      checkOBBTChain forbTree (priorCuts ++ [obbtNextCut c]) rest

theorem checkOBBTChain_sound {forbTree : RowTree} {n : Fin 21 × Fin 19 → ℕ}
    (hsupp : ∀ p, inK p = false → n p = 0)
    (hforb : ∀ p, getCell forbTree p.1.val p.2.val ≠ 0 → n p = 0)
    (hload : ∀ q : Fin 21 × Fin 19, boxLoad n q.1 q.2 ≤ 5)
    (htot : (∑ p : Fin 21 × Fin 19, n p) = 201)
    {priorCuts : List CoordCut} {certs : List OBBTCert}
    (hcuts : ∀ cut ∈ priorCuts, cut.sign * (n cut.pt : ℤ) ≤ cut.rhs)
    (heqs : ∀ c ∈ certs, ∀ e ∈ c.eqMults, boxLoad n e.1 e.2.1 = 5)
    (hchain : checkOBBTChain forbTree priorCuts certs = true) :
    False := by
  induction certs generalizing priorCuts with
  | nil => simp [checkOBBTChain] at hchain
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [checkOBBTChain, checkOBBTCert, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hchain
      obtain ⟨hsign0, ⟨⟨_, _⟩, hgrid⟩, hscore⟩ := hchain
      simp only [hsign0, ite_true, decide_eq_true_eq] at hscore
      have hineq := obbt_main_ineq hsupp hforb hload htot hcuts (heqs c (by simp)) hgrid
      rw [hsign0] at hineq
      linarith
    | cons c2 rest2 =>
      simp only [checkOBBTChain, Bool.and_eq_true] at hchain
      obtain ⟨⟨hsign_ne, hcert⟩, htail⟩ := hchain
      simp only [checkOBBTCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
      obtain ⟨⟨⟨hD_pos, _⟩, hgrid⟩, hscore⟩ := hcert
      have hsign_eq_false : (c.targetSign == 0) = false := by
        simpa [bne] using hsign_ne
      simp only [hsign_eq_false, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hscore
      have hineq := obbt_main_ineq hsupp hforb hload htot hcuts (heqs c (by simp)) hgrid
      -- Integer rounding: D * (bound - 1) < score ≤ D * (sign * n(pt)) with D > 0 → bound ≤ sign * n(pt)
      have hlt : c.denom * (c.claimedBound - 1) < c.denom * (c.targetSign * (n c.targetPt : ℤ)) :=
        lt_of_lt_of_le hscore hineq
      have hbound : c.claimedBound ≤ c.targetSign * (n c.targetPt : ℤ) := by
        have h1 : c.claimedBound - 1 < c.targetSign * (n c.targetPt : ℤ) :=
          lt_of_mul_lt_mul_left hlt hD_pos.le
        omega
      have hnew_cut : (obbtNextCut c).sign * (n (obbtNextCut c).pt : ℤ) ≤ (obbtNextCut c).rhs := by
        simp only [obbtNextCut, neg_mul]
        linarith
      apply ih (priorCuts := priorCuts ++ [obbtNextCut c])
      · intro cut hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hcuts cut h1
        · simp only [List.mem_singleton] at h2
          rwa [h2]
      · exact fun c' hc' => heqs c' (by simp [hc'])
      · exact htail

end C19StripRepair
