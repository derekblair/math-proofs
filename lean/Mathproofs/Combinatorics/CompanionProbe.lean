import Mathlib

/-! A group-action certificate for avoiding collisions by conjugation probes.
Each discrepancy can rule out at most one of the chosen starting sheets,
provided the probe conjugates are separated by nonidentity central elements.
This file does not construct the probes or assert a graph-cover theorem. -/
namespace Mathproofs.CompanionProbe

variable {G S : Type*} [Group G] [MulAction G S]

def IsCentral (c : G) : Prop := ∀ g : G, c * g = g * c

def conjugate (q a : G) : G := q⁻¹ * a * q

theorem central_fix_eq_one (x : S) (c : G)
    (htrans : ∀ y : S, ∃ q : G, q • x = y)
    (hfaith : ∀ a : G, (∀ y : S, a • y = y) → a = 1)
    (hcentral : IsCentral c) (hfix : c • x = x) : c = 1 := by
  apply hfaith
  intro y
  obtain ⟨q, rfl⟩ := htrans y
  calc
    c • (q • x) = (c * q) • x := (mul_smul _ _ _).symm
    _ = (q * c) • x := by rw [hcentral q]
    _ = q • (c • x) := mul_smul _ _ _
    _ = q • x := by rw [hfix]

theorem conjugate_fixes (q a : G) (x : S)
    (h : a • (q • x) = q • x) : conjugate q a • x = x := by
  simp only [conjugate, mul_smul, h, inv_smul_smul]

theorem probe_fixed_unique {n : Nat} (q : Fin n → G) (a : G) (x : S)
    (htrans : ∀ y : S, ∃ g : G, g • x = y)
    (hfaith : ∀ g : G, (∀ y : S, g • y = y) → g = 1)
    (hprobe : ∀ i j : Fin n, i ≠ j → ∃ c : G, c ≠ 1 ∧ IsCentral c ∧
      conjugate (q i) a = c * conjugate (q j) a)
    {i j : Fin n}
    (hi : a • (q i • x) = q i • x) (hj : a • (q j • x) = q j • x) :
    i = j := by
  by_contra hij
  obtain ⟨c, hc, hcentral, hq⟩ := hprobe i j hij
  have hci := conjugate_fixes (q i) a x hi
  have hcj := conjugate_fixes (q j) a x hj
  rw [hq, mul_smul, hcj] at hci
  exact hc (central_fix_eq_one x c htrans hfaith hcentral hci)

theorem exists_sheet_without_fixed_discrepancy {n m : Nat}
    (q : Fin n → G) (a : Fin m → G) (x : S) (hm : m < n)
    (htrans : ∀ y : S, ∃ g : G, g • x = y)
    (hfaith : ∀ g : G, (∀ y : S, g • y = y) → g = 1)
    (hprobe : ∀ k : Fin m, ∀ i j : Fin n, i ≠ j →
      ∃ c : G, c ≠ 1 ∧ IsCentral c ∧
        conjugate (q i) (a k) = c * conjugate (q j) (a k)) :
    ∃ i : Fin n, ∀ k : Fin m, a k • (q i • x) ≠ q i • x := by
  classical
  by_contra hn
  push_neg at hn
  choose f hf using hn
  have h_inj : Function.Injective f := by
    intro i j e
    have h_j : a (f i) • (q j • x) = q j • x := by rw [e]; exact hf j
    exact probe_fixed_unique q (a (f i)) x htrans hfaith (hprobe (f i)) (hf i) h_j
  have hle := Fintype.card_le_of_injective f h_inj
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  exact (Nat.not_le_of_lt hm) hle

theorem central_pow (c : G) (h : IsCentral c) (n : Nat) : IsCentral (c ^ n) := by
  intro g
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      c ^ (n + 1) * g = c ^ n * (c * g) := by rw [pow_succ, mul_assoc]
      _ = c ^ n * (g * c) := by rw [h g]
      _ = (c ^ n * g) * c := by rw [mul_assoc]
      _ = (g * c ^ n) * c := by rw [ih]
      _ = g * c ^ (n + 1) := by rw [pow_succ, mul_assoc]

theorem conjugate_pow_of_central_increment (q a c : G)
    (hcenter : IsCentral c) (h : conjugate q a = a * c) (n : Nat) :
    conjugate (q ^ n) a = a * c ^ n := by
  induction n with
  | zero => simp [conjugate]
  | succ n ih =>
    calc
      conjugate (q ^ (n+1)) a = q⁻¹ * conjugate (q^n) a * q := by
        simp only [conjugate, pow_succ, mul_inv_rev]
        group
      _ = (q⁻¹ * (a * c^n)) * q := by rw [ih]
      _ = q⁻¹ * a * (c^n * q) := by group
      _ = q⁻¹ * a * (q * c^n) := by rw [central_pow c hcenter n q]
      _ = (q⁻¹ * a * q) * c^n := by group
      _ = (a * c) * c^n := by change conjugate q a * c^n = _; rw [h]
      _ = a * c^(n+1) := by rw [pow_succ', mul_assoc]

#print axioms central_fix_eq_one
#print axioms exists_sheet_without_fixed_discrepancy
#print axioms conjugate_pow_of_central_increment

end Mathproofs.CompanionProbe
