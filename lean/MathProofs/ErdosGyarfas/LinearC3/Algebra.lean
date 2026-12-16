import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import MathProofs.ErdosGyarfas.LinearC3.VoltageLift

/-!
# Algebraic decompositions of `C₃`-actions

Implements the four equivariant decompositions reducing any `C₃`-action `T` (`T³ = id`)
on a vector space over any field (or any finite abelian group of order coprime to
`{2, 3, 5, 7, 13, 19, 31}`) to the four certificate models:

1. **Generic / Coprime (`MulBij A 3`)**: `A ↪ A₀ × A₁` with `T|_{A₀} = id` and
   `(I + T + T²)|_{A₁} = 0`, smooth-norm injectivity `(a + bT)(a + bT²) = (a² - ab + b²)I`,
   and conjugation zeroing the `A₁`-component of the first exponent-`1` chord.
2. **Characteristics `2` and `5`**: `A ↪ (A₀ × A₀) × A₁` where both factors carry
   `𝔽_p[z]/(z² + z + 1)`-module structures (`EisModP`).
3. **Characteristics `7, 13, 19, 31`**: `A ↪ A₀ × A₁ × A₂` via explicit Lagrange
   idempotents for `ω ∈ {2, 3, 7, 5}`.
4. **Characteristic `3`**: `A ↪ A × A × A` via `a ↦ (a, (T - I)a, (T - I)²a)` into
   the `3 × 3` Jordan block `J₃(x, y, z) = (x + y, y + z, z)`, with conjugation zeroing
   the first two coordinates of the first exponent-`1` chord.
-/

namespace EGLinearC3

private theorem zmod3_cases' (e : ZMod 3) : e = 0 ∨ e = 1 ∨ e = 2 := by
  rcases e with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ## Multiplication injectivity, bijectivity, and smooth integers -/

/-- Multiplication by `m : ℕ` is injective on `A`. -/
def MulInj (A : Type*) [AddCommGroup A] (m : ℕ) : Prop :=
  ∀ a : A, m • a = 0 → a = 0

/-- Multiplication by `m : ℕ` is bijective on `A`. -/
def MulBij (A : Type*) [AddCommGroup A] (m : ℕ) : Prop :=
  Function.Bijective (fun a : A => m • a)

theorem mulInj_of_mulBij {A : Type*} [AddCommGroup A] {m : ℕ} (h : MulBij A m) : MulInj A m := by
  intro a ha
  exact h.1 (by simpa using ha)

theorem mulInj_one (A : Type*) [AddCommGroup A] : MulInj A 1 := by
  intro a ha; simpa using ha

theorem mulInj_mul {A : Type*} [AddCommGroup A] {m n : ℕ}
    (hm : MulInj A m) (hn : MulInj A n) : MulInj A (m * n) := by
  intro a ha
  rw [mul_nsmul'] at ha
  exact hn a (hm (n • a) ha)

theorem mulInj_of_dvd {A : Type*} [AddCommGroup A] {m n : ℕ}
    (hdvd : m ∣ n) (hn : MulInj A n) : MulInj A m := by
  rcases hdvd with ⟨k, rfl⟩
  intro a ha
  apply hn a
  rw [mul_comm, mul_nsmul', ha, smul_zero]

/-- On any vector space over a field of characteristic `q ≠ p` (`p` prime),
multiplication by `p` is bijective. -/
theorem mulBij_of_charP_ne {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {q : ℕ} [CharP K q] {p : ℕ} (hp : Nat.Prime p) (hne : q ≠ p) : MulBij V p := by
  have hpK : (p : K) ≠ 0 := by
    intro h0
    have hdvd : q ∣ p := (CharP.cast_eq_zero_iff K q p).1 h0
    rcases CharP.char_is_prime_or_zero K q with hq_prime | rfl
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq_prime hp).1 hdvd)
    · exact hp.ne_zero (zero_dvd_iff.1 hdvd)
  have hsmul : ∀ v : V, p • v = (p : K) • v := fun v => (Nat.cast_smul_eq_nsmul K p v).symm
  constructor
  · intro x y hxy
    dsimp only at hxy
    simp only [hsmul] at hxy
    have h := congrArg ((p : K)⁻¹ • ·) hxy
    simpa [inv_smul_smul₀ hpK] using h
  · intro y
    refine ⟨(p : K)⁻¹ • y, ?_⟩
    dsimp only
    simp [hsmul, smul_inv_smul₀ hpK]

/-- On any finite abelian group `A`, multiplication by any `m` coprime to `|A|` is bijective. -/
theorem mulBij_of_coprime_card {A : Type*} [AddCommGroup A] [Fintype A] {m : ℕ}
    (hcop : Nat.Coprime (Fintype.card A) m) : MulBij A m := by
  rw [MulBij, Finite.injective_iff_bijective.symm]
  intro x y hxy
  dsimp only at hxy
  have hdiff : m • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
  have hdvd_m : addOrderOf (x - y) ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hdiff
  have hdvd_card : addOrderOf (x - y) ∣ Fintype.card A := addOrderOf_dvd_card
  have hdvd1 : addOrderOf (x - y) ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdvd_card hdvd_m
  have hord1 : addOrderOf (x - y) = 1 := Nat.eq_one_of_dvd_one hdvd1
  have hzero : 1 • (x - y) = 0 := by rw [← hord1]; exact addOrderOf_nsmul_eq_zero (x - y)
  simpa using sub_eq_zero.1 (by simpa using hzero)

/-- The seven bad rational primes of the generic certificate. -/
def allowedPrimes : List ℕ := [2, 3, 5, 7, 13, 19, 31]

/-- Strip all factors of `p` from `n` (with explicit fuel). -/
def stripPrime : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | fuel + 1, p, n =>
      if n % p == 0 then stripPrime fuel p (n / p) else n

/-- Test whether `n > 0` has all its prime factors among the primes enabled in `mask`
(bit `idx` corresponds to `allowedPrimes[idx]`). -/
def isSmoothMask (mask n : ℕ) : Bool :=
  if n == 0 then false
  else
    let n := if (mask >>> 0) % 2 == 1 then stripPrime 64 2 n else n
    let n := if (mask >>> 1) % 2 == 1 then stripPrime 64 3 n else n
    let n := if (mask >>> 2) % 2 == 1 then stripPrime 64 5 n else n
    let n := if (mask >>> 3) % 2 == 1 then stripPrime 64 7 n else n
    let n := if (mask >>> 4) % 2 == 1 then stripPrime 64 13 n else n
    let n := if (mask >>> 5) % 2 == 1 then stripPrime 64 19 n else n
    let n := if (mask >>> 6) % 2 == 1 then stripPrime 64 31 n else n
    n == 1

private theorem mulInj_of_stripPrime {A : Type*} [AddCommGroup A] {p : ℕ}
    (hp : MulInj A p) : ∀ (fuel n : ℕ), MulInj A (stripPrime fuel p n) → MulInj A n := by
  intro fuel
  induction fuel with
  | zero => intro n h; exact h
  | succ fuel ih =>
    intro n h
    unfold stripPrime at h
    by_cases hmod : n % p = 0
    · simp only [hmod, beq_self_eq_true, ite_true] at h
      have hdiv : MulInj A (n / p) := ih (n / p) h
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [← hmul]
      exact mulInj_mul hp hdiv
    · have hbeq : (n % p == 0) = false := beq_false_of_ne hmod
      simp only [hbeq, Bool.false_eq_true, ite_false] at h
      exact h

private theorem mulInj_step {A : Type*} [AddCommGroup A] {mask idx p n : ℕ}
    (hp : (mask >>> idx) % 2 = 1 → MulInj A p)
    (h : MulInj A (if ((mask >>> idx) % 2 == 1) = true then stripPrime 64 p n else n)) :
    MulInj A n := by
  by_cases hb : (mask >>> idx) % 2 = 1
  · have hbt : ((mask >>> idx) % 2 == 1) = true := beq_iff_eq.2 hb
    simp only [hbt, ite_true] at h
    exact mulInj_of_stripPrime (hp hb) 64 n h
  · have hbf : ((mask >>> idx) % 2 == 1) = false := beq_false_of_ne hb
    simp only [hbf, Bool.false_eq_true, ite_false] at h
    exact h

/-- Hypothesis predicate that every prime enabled in `mask` acts injectively on `A`. -/
def MaskInj (A : Type*) [AddCommGroup A] (mask : ℕ) : Prop :=
  ((mask >>> 0) % 2 = 1 → MulInj A 2) ∧
  ((mask >>> 1) % 2 = 1 → MulInj A 3) ∧
  ((mask >>> 2) % 2 = 1 → MulInj A 5) ∧
  ((mask >>> 3) % 2 = 1 → MulInj A 7) ∧
  ((mask >>> 4) % 2 = 1 → MulInj A 13) ∧
  ((mask >>> 5) % 2 = 1 → MulInj A 19) ∧
  ((mask >>> 6) % 2 = 1 → MulInj A 31)

theorem mulInj_of_isSmoothMask {A : Type*} [AddCommGroup A] {mask n : ℕ}
    (hmask : MaskInj A mask) (hs : isSmoothMask mask n = true) : MulInj A n := by
  unfold isSmoothMask at hs
  by_cases hn0 : n = 0
  · simp [hn0] at hs
  · have hbeq : (n == 0) = false := beq_false_of_ne hn0
    simp only [hbeq, Bool.false_eq_true, ite_false] at hs
    have h1 : (let n := if (mask >>> 0) % 2 == 1 then stripPrime 64 2 n else n
               let n := if (mask >>> 1) % 2 == 1 then stripPrime 64 3 n else n
               let n := if (mask >>> 2) % 2 == 1 then stripPrime 64 5 n else n
               let n := if (mask >>> 3) % 2 == 1 then stripPrime 64 7 n else n
               let n := if (mask >>> 4) % 2 == 1 then stripPrime 64 13 n else n
               let n := if (mask >>> 5) % 2 == 1 then stripPrime 64 19 n else n
               let n := if (mask >>> 6) % 2 == 1 then stripPrime 64 31 n else n
               n) = 1 := beq_iff_eq.1 hs
    rcases hmask with ⟨h2, h3, h5, h7, h13, h19, h31⟩
    have hdone : MulInj A 1 := mulInj_one A
    rw [← h1] at hdone
    exact mulInj_step h2 (mulInj_step h3 (mulInj_step h5 (mulInj_step h7
      (mulInj_step h13 (mulInj_step h19 (mulInj_step h31 hdone))))))

/-! ## Product of `C₃`-actions -/

/-- Product `C₃`-action on `A × B`. -/
def C3Action.prod {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (actA : C3Action A) (actB : C3Action B) : C3Action (A × B) where
  toFun := AddMonoidHom.prodMap actA.toFun actB.toFun
  cube x := by ext <;> simp [actA.cube, actB.cube]

@[simp] theorem C3Action.prod_pow {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (actA : C3Action A) (actB : C3Action B) (e : ZMod 3) (x : A × B) :
    (actA.prod actB).pow e x = (actA.pow e x.1, actB.pow e x.2) := by
  rcases zmod3_cases' e with rfl | rfl | rfl
  · simp [C3Action.pow_zero]
  · simp [C3Action.pow_one, C3Action.prod]
    rfl
  · simp [C3Action.pow_two, C3Action.prod]
    rfl

/-- Trivial `C₃`-action `T = id`. -/
def C3Action.trivial (A : Type*) [AddCommGroup A] : C3Action A where
  toFun := AddMonoidHom.id A
  cube _ := rfl

@[simp] theorem C3Action.trivial_pow {A : Type*} [AddCommGroup A] (e : ZMod 3) (a : A) :
    (C3Action.trivial A).pow e a = a := by
  rcases zmod3_cases' e with rfl | rfl | rfl
  · simp [C3Action.pow_zero]
  · simp [C3Action.pow_one, C3Action.trivial]
  · simp [C3Action.pow_two, C3Action.trivial]

/-! ## Decomposition 1: Generic / Coprime (`MulBij A 3`) -/

/-- The `T`-fixed subgroup `{a ∈ A | T a = a}`. -/
def fixedSubgroup {A : Type*} [AddCommGroup A] (act : C3Action A) : AddSubgroup A where
  carrier := {a : A | act.toFun a = a}
  add_mem' {x y} hx hy := by
    change act.toFun (x + y) = x + y
    rw [map_add, hx, hy]
  zero_mem' := map_zero act.toFun
  neg_mem' {x} hx := by
    change act.toFun (-x) = -x
    rw [map_neg, hx]

/-- The cyclotomic complement `{a ∈ A | a + T a + T² a = 0}`. -/
def compSubgroup {A : Type*} [AddCommGroup A] (act : C3Action A) : AddSubgroup A where
  carrier := {a : A | a + act.toFun a + act.toFun (act.toFun a) = 0}
  add_mem' {x y} hx hy := by
    change x + y + act.toFun (x + y) + act.toFun (act.toFun (x + y)) = 0
    simp only [map_add]
    calc x + y + (act.toFun x + act.toFun y) + (act.toFun (act.toFun x) + act.toFun (act.toFun y))
        = (x + act.toFun x + act.toFun (act.toFun x)) +
          (y + act.toFun y + act.toFun (act.toFun y)) := by abel
      _ = 0 + 0 := by rw [hx, hy]
      _ = 0 := zero_add 0
  zero_mem' := by simp
  neg_mem' {x} hx := by
    change -x + act.toFun (-x) + act.toFun (act.toFun (-x)) = 0
    simp only [map_neg]
    calc -x + -act.toFun x + -act.toFun (act.toFun x)
        = -(x + act.toFun x + act.toFun (act.toFun x)) := by abel
      _ = -0 := by rw [hx]
      _ = 0 := neg_zero

/-- The restricted `C₃`-action on `compSubgroup act`. -/
def compAction {A : Type*} [AddCommGroup A] (act : C3Action A) : C3Action (compSubgroup act) where
  toFun := {
    toFun := fun x => ⟨act.toFun x.1, by
      change act.toFun x.1 + act.toFun (act.toFun x.1) + act.toFun (act.toFun (act.toFun x.1)) = 0
      rw [act.cube]
      have hx : x.1 + act.toFun x.1 + act.toFun (act.toFun x.1) = 0 := x.2
      calc act.toFun x.1 + act.toFun (act.toFun x.1) + x.1
          = x.1 + act.toFun x.1 + act.toFun (act.toFun x.1) := by abel
        _ = 0 := hx⟩
    map_zero' := by ext; simp
    map_add' := fun x y => by ext; simp
  }
  cube x := by ext; exact act.cube x.1

/-- An Eisenstein `C₃`-action: `eisAct act a b x = a • x + b • T x`. -/
def eisAct {A : Type*} [AddCommGroup A] (act : C3Action A) (a b : ℤ) (x : A) : A :=
  a • x + b • act.toFun x

theorem eisAct_zero_left {A : Type*} [AddCommGroup A] (act : C3Action A) (x : A) :
    eisAct act 0 0 x = 0 := by
  simp [eisAct]

theorem eisAct_one {A : Type*} [AddCommGroup A] (act : C3Action A) (x : A) :
    eisAct act 1 0 x = x := by
  simp [eisAct]

theorem eisAct_add {A : Type*} [AddCommGroup A] (act : C3Action A) (a b c d : ℤ) (x : A) :
    eisAct act (a + c) (b + d) x = eisAct act a b x + eisAct act c d x := by
  simp only [eisAct, add_zsmul]
  abel

theorem eisAct_sub {A : Type*} [AddCommGroup A] (act : C3Action A) (a b c d : ℤ) (x : A) :
    eisAct act (a - c) (b - d) x = eisAct act a b x - eisAct act c d x := by
  simp only [eisAct, sub_zsmul]
  abel

theorem eisAct_map_add {A : Type*} [AddCommGroup A] (act : C3Action A) (a b : ℤ) (x y : A) :
    eisAct act a b (x + y) = eisAct act a b x + eisAct act a b y := by
  simp only [eisAct, map_add, smul_add]
  abel

theorem eisAct_map_zero {A : Type*} [AddCommGroup A] (act : C3Action A) (a b : ℤ) :
    eisAct act a b 0 = 0 := by
  simp [eisAct]

theorem eisAct_zsmul {A : Type*} [AddCommGroup A] (act : C3Action A) (k a b : ℤ) (x : A) :
    k • eisAct act a b x = eisAct act (k * a) (k * b) x := by
  simp only [eisAct, smul_add, mul_zsmul]

theorem eisAct_nsmul {A : Type*} [AddCommGroup A] (act : C3Action A) (k : ℕ) (a b : ℤ) (x : A) :
    k • eisAct act a b x = eisAct act ((k : ℤ) * a) ((k : ℤ) * b) x := by
  rw [← natCast_zsmul, eisAct_zsmul]

/-- Multiplication law for `eisAct` when `I + T + T² = 0`. -/
theorem eisAct_mul {A : Type*} [AddCommGroup A] {act : C3Action A}
    (hcyc : ∀ x : A, x + act.toFun x + act.toFun (act.toFun x) = 0)
    (a b c d : ℤ) (x : A) :
    eisAct act a b (eisAct act c d x) =
      eisAct act (a * c - b * d) (a * d + b * c - b * d) x := by
  have hT2 : act.toFun (act.toFun x) = -x - act.toFun x := by
    have h := eq_neg_of_add_eq_zero_right (hcyc x)
    rw [h]; abel
  simp only [eisAct, map_add, map_zsmul, smul_add, hT2, sub_zsmul, add_zsmul,
    smul_neg, smul_sub, mul_zsmul]
  abel

/-- Norm identity `(a - b - bT)(a + bT) = (a² - ab + b²) • I` when `I + T + T² = 0`. -/
theorem eisAct_conj_mul {A : Type*} [AddCommGroup A] {act : C3Action A}
    (hcyc : ∀ x : A, x + act.toFun x + act.toFun (act.toFun x) = 0)
    (a b : ℤ) (x : A) :
    eisAct act (a - b) (-b) (eisAct act a b x) = (a * a - a * b + b * b) • x := by
  rw [eisAct_mul hcyc]
  have h1 : (a - b) * a - (-b) * b = a * a - a * b + b * b := by ring
  have h2 : (a - b) * b + (-b) * a - (-b) * b = 0 := by ring
  rw [h1, h2]
  simp [eisAct]

/-- Multiplication law on a trivial `C₃`-module (`T = id`) when `b = 0` and `d = 0`. -/
theorem eisAct_trivial_mul {A : Type*} [AddCommGroup A] (a b c d : ℤ) (x : A)
    (hb : b = 0) (hd : d = 0) :
    eisAct (C3Action.trivial A) a b (eisAct (C3Action.trivial A) c d x) =
      eisAct (C3Action.trivial A) (a * c - b * d) (a * d + b * c - b * d) x := by
  subst hb; subst hd
  simp [eisAct, mul_zsmul]

/-- For `act` with `MulBij A 3`, `A` embeds equivariantly into `fixedSubgroup act × compSubgroup act`,
and on `compSubgroup act` the map `t ↦ t - T t` is surjective (giving root conjugation). -/
theorem exists_split_of_mulBij_three {A : Type*} [AddCommGroup A] (act : C3Action A)
    (h3 : MulBij A 3) :
    ∃ (f : C3Action.Hom act ((C3Action.trivial (fixedSubgroup act)).prod (compAction act))),
      Function.Injective f.toAddMonoidHom ∧
      (∀ x : compSubgroup act, ∃ t : compSubgroup act, x + t - (compAction act).toFun t = 0) := by
  let e3 : A ≃ A := Equiv.ofBijective (fun a : A => 3 • a) h3
  have h3_inv : ∀ a : A, 3 • e3.symm a = a := fun a => e3.apply_symm_apply a
  have h3_inj : MulInj A 3 := mulInj_of_mulBij h3
  have hinv_add : ∀ x y : A, e3.symm (x + y) = e3.symm x + e3.symm y := by
    intro x y
    apply h3.1
    dsimp only
    rw [smul_add, h3_inv, h3_inv, h3_inv]
  have hinv_T : ∀ x : A, act.toFun (e3.symm x) = e3.symm (act.toFun x) := by
    intro x
    apply h3.1
    dsimp only
    rw [← map_nsmul, h3_inv, h3_inv]
  let p0 : A → A := fun a => e3.symm (a + act.toFun a + act.toFun (act.toFun a))
  have hp0_fix : ∀ a : A, act.toFun (p0 a) = p0 a := by
    intro a
    dsimp only [p0]
    rw [hinv_T]
    congr 1
    simp only [map_add, act.cube]
    abel
  have hp0_add : ∀ x y : A, p0 (x + y) = p0 x + p0 y := by
    intro x y
    dsimp only [p0]
    rw [← hinv_add]
    congr 1
    simp only [map_add]
    abel
  have hp0_zero : p0 0 = 0 := by
    apply h3.1
    dsimp only [p0]
    rw [map_zero, map_zero, add_zero, add_zero, h3_inv, smul_zero]
  let p1 : A → A := fun a => a - p0 a
  have hp1_comp : ∀ a : A, p1 a + act.toFun (p1 a) + act.toFun (act.toFun (p1 a)) = 0 := by
    intro a
    dsimp only [p1]
    simp only [map_sub, hp0_fix]
    have h3p0 : 3 • p0 a = a + act.toFun a + act.toFun (act.toFun a) := h3_inv _
    have h3sum : p0 a + p0 a + p0 a = 3 • p0 a := by abel
    calc a - p0 a + (act.toFun a - p0 a) + (act.toFun (act.toFun a) - p0 a)
        = (a + act.toFun a + act.toFun (act.toFun a)) - (p0 a + p0 a + p0 a) := by abel
      _ = (a + act.toFun a + act.toFun (act.toFun a)) - 3 • p0 a := by rw [h3sum]
      _ = 0 := by rw [h3p0, sub_self]
  let fHom : A →+ fixedSubgroup act × compSubgroup act := {
    toFun := fun a => (⟨p0 a, hp0_fix a⟩, ⟨p1 a, hp1_comp a⟩)
    map_zero' := by ext <;> simp [p1, hp0_zero]
    map_add' := fun x y => by
      ext
      · exact hp0_add x y
      · change x + y - p0 (x + y) = (x - p0 x) + (y - p0 y)
        rw [hp0_add]; abel
  }
  have hp0_T : ∀ a : A, p0 (act.toFun a) = p0 a := by
    intro a
    dsimp only [p0]
    congr 1
    rw [act.cube]
    abel
  refine ⟨⟨fHom, ?_⟩, ?_, ?_⟩
  · intro a
    ext
    · exact hp0_T a
    · change act.toFun a - p0 (act.toFun a) = act.toFun (a - p0 a)
      rw [map_sub, hp0_fix, hp0_T]
  · intro x y hxy
    have h0 : p0 x = p0 y := congrArg (fun z => z.1.1) hxy
    have h1 : x - p0 x = y - p0 y := congrArg (fun z => z.2.1) hxy
    calc x = (x - p0 x) + p0 x := by abel
      _ = (y - p0 y) + p0 y := by rw [h1, h0]
      _ = y := by abel
  · intro x
    let tVal : A := -(e3.symm (2 • x.1 + act.toFun x.1))
    have ht_mem : tVal ∈ compSubgroup act := by
      change tVal + act.toFun tVal + act.toFun (act.toFun tVal) = 0
      apply h3_inj
      rw [smul_add, smul_add, ← map_nsmul, ← map_nsmul, ← map_nsmul]
      dsimp only [tVal]
      simp only [smul_neg, h3_inv, map_neg, map_add, map_nsmul, act.cube]
      have hx : x.1 + act.toFun x.1 + act.toFun (act.toFun x.1) = 0 := x.2
      calc -(2 • x.1 + act.toFun x.1) + -(2 • act.toFun x.1 + act.toFun (act.toFun x.1)) +
            -(2 • act.toFun (act.toFun x.1) + x.1)
          = -(3 • (x.1 + act.toFun x.1 + act.toFun (act.toFun x.1))) := by abel
        _ = 0 := by rw [hx, smul_zero, neg_zero]
    refine ⟨⟨tVal, ht_mem⟩, ?_⟩
    ext
    change x.1 + tVal - act.toFun tVal = 0
    apply h3_inj
    rw [smul_sub, smul_add, ← map_nsmul]
    dsimp only [tVal]
    simp only [smul_neg, h3_inv, map_neg, map_add, map_nsmul]
    have hx : x.1 + act.toFun x.1 + act.toFun (act.toFun x.1) = 0 := x.2
    calc 3 • x.1 + -(2 • x.1 + act.toFun x.1) - -(2 • act.toFun x.1 + act.toFun (act.toFun x.1))
        = x.1 + act.toFun x.1 + act.toFun (act.toFun x.1) := by abel
      _ = 0 := hx

theorem mulInj_fixedSubgroup {A : Type*} [AddCommGroup A] {act : C3Action A} {m : ℕ}
    (h : MulInj A m) : MulInj (fixedSubgroup act) m := by
  intro x hx
  ext
  exact h x.1 (congrArg Subtype.val hx)

theorem mulInj_compSubgroup {A : Type*} [AddCommGroup A] {act : C3Action A} {m : ℕ}
    (h : MulInj A m) : MulInj (compSubgroup act) m := by
  intro x hx
  ext
  exact h x.1 (congrArg Subtype.val hx)

theorem maskInj_fixedSubgroup {A : Type*} [AddCommGroup A] {act : C3Action A} {mask : ℕ}
    (h : MaskInj A mask) : MaskInj (fixedSubgroup act) mask :=
  ⟨fun b => mulInj_fixedSubgroup (h.1 b),
   fun b => mulInj_fixedSubgroup (h.2.1 b),
   fun b => mulInj_fixedSubgroup (h.2.2.1 b),
   fun b => mulInj_fixedSubgroup (h.2.2.2.1 b),
   fun b => mulInj_fixedSubgroup (h.2.2.2.2.1 b),
   fun b => mulInj_fixedSubgroup (h.2.2.2.2.2.1 b),
   fun b => mulInj_fixedSubgroup (h.2.2.2.2.2.2 b)⟩

theorem maskInj_compSubgroup {A : Type*} [AddCommGroup A] {act : C3Action A} {mask : ℕ}
    (h : MaskInj A mask) : MaskInj (compSubgroup act) mask :=
  ⟨fun b => mulInj_compSubgroup (h.1 b),
   fun b => mulInj_compSubgroup (h.2.1 b),
   fun b => mulInj_compSubgroup (h.2.2.1 b),
   fun b => mulInj_compSubgroup (h.2.2.2.1 b),
   fun b => mulInj_compSubgroup (h.2.2.2.2.1 b),
   fun b => mulInj_compSubgroup (h.2.2.2.2.2.1 b),
   fun b => mulInj_compSubgroup (h.2.2.2.2.2.2 b)⟩

/-! ## Decomposition 2: Characteristics `2` and `5` (`𝔽_p[z]/(z² + z + 1)`-modules) -/

/-- An `𝔽_p[z]/(z² + z + 1)`-module: an additive `p`-torsion group `M` equipped with
an additive endomorphism `Z` satisfying `m + Z m + Z (Z m) = 0`. -/
structure EisModP (p : ℕ) (M : Type*) [AddCommGroup M] where
  tor : ∀ m : M, p • m = 0
  Z : M →+ M
  poly : ∀ m : M, m + Z m + Z (Z m) = 0

namespace EisModP

/-- Scalar multiplication by `a + b z ∈ 𝔽_p[z]/(z² + z + 1)`. -/
def smul {p : ℕ} {M : Type*} [AddCommGroup M] (em : EisModP p M) (a b : ℕ) (m : M) : M :=
  a • m + b • em.Z m

theorem smul_mod {p : ℕ} {M : Type*} [AddCommGroup M] (em : EisModP p M) (a b : ℕ) (m : M) :
    em.smul (a % p) (b % p) m = em.smul a b m := by
  have hmod : ∀ (k : ℕ) (x : M), (k % p) • x = k • x := by
    intro k x
    have hdiv := Nat.div_add_mod k p
    calc (k % p) • x = (p * (k / p)) • x + (k % p) • x := by
          rw [mul_comm, mul_nsmul', em.tor, smul_zero, zero_add]
      _ = (p * (k / p) + k % p) • x := (add_nsmul _ _ _).symm
      _ = k • x := by rw [hdiv]
  simp only [smul, hmod]

theorem smul_add_left {p : ℕ} {M : Type*} [AddCommGroup M] (em : EisModP p M)
    (a b c d : ℕ) (m : M) :
    em.smul (a + c) (b + d) m = em.smul a b m + em.smul c d m := by
  simp only [smul, add_nsmul]; abel

theorem smul_map_add {p : ℕ} {M : Type*} [AddCommGroup M] (em : EisModP p M)
    (a b : ℕ) (x y : M) :
    em.smul a b (x + y) = em.smul a b x + em.smul a b y := by
  simp only [smul, map_add, smul_add]; abel

theorem smul_zero_right {p : ℕ} {M : Type*} [AddCommGroup M] (em : EisModP p M)
    (a b : ℕ) : em.smul a b 0 = 0 := by
  simp [smul]

theorem smul_zero_left {p : ℕ} {M : Type*} [AddCommGroup M] (em : EisModP p M)
    (m : M) : em.smul 0 0 m = 0 := by
  simp [smul]

theorem smul_one {p : ℕ} {M : Type*} [AddCommGroup M] (em : EisModP p M)
    (m : M) : em.smul 1 0 m = m := by
  simp [smul]

/-- Multiplication formula in `EisModP p` using nonnegative `Nat` arithmetic modulo `p`. -/
theorem smul_mul_mod {p : ℕ} (hp : 0 < p) {M : Type*} [AddCommGroup M] (em : EisModP p M)
    (a b c d : ℕ) (m : M) :
    em.smul a b (em.smul c d m) =
      em.smul ((a * c + (p - 1) * (b * d)) % p)
              ((a * d + b * c + (p - 1) * (b * d)) % p) m := by
  rw [em.smul_mod]
  have hneg : ∀ x : M, (p - 1) • x = -x := by
    intro x
    have h1 : (p - 1) • x + x = 0 := by
      calc (p - 1) • x + x = ((p - 1) + 1) • x := by rw [add_nsmul, one_smul]
        _ = p • x := by rw [Nat.sub_add_cancel hp]
        _ = 0 := em.tor x
    exact eq_neg_of_add_eq_zero_left h1
  have hZ2 : em.Z (em.Z m) = -m - em.Z m := by
    have h := eq_neg_of_add_eq_zero_right (em.poly m)
    rw [h]; abel
  simp only [smul, map_add, map_nsmul, smul_add, hZ2, add_nsmul, ← mul_nsmul',
    smul_sub, smul_neg]
  have hneg_bd : ((p - 1) * (b * d)) • m = -((b * d) • m) := by
    rw [mul_nsmul', hneg]
  have hneg_bdZ : ((p - 1) * (b * d)) • em.Z m = -((b * d) • em.Z m) := by
    rw [mul_nsmul', hneg]
  rw [hneg_bd, hneg_bdZ]
  abel

/-- For `p ∈ {2, 5}` (where `z² + z + 1` is irreducible over `𝔽_p`), every nonzero
`(a, b) ∈ {0..p-1}²` acts injectively on any `EisModP p M`. -/
theorem smul_eq_zero_imp {p : ℕ} (hp : p = 2 ∨ p = 5) {M : Type*} [AddCommGroup M]
    (em : EisModP p M) {a b : ℕ} (ha : a < p) (hb : b < p) (hnz : a ≠ 0 ∨ b ≠ 0)
    {m : M} (hm : em.smul a b m = 0) : m = 0 := by
  have hp0 : 0 < p := by omega
  have hex : ∃ c d : ℕ, (c * a + (p - 1) * (d * b)) % p = 1 ∧
      (c * b + d * a + (p - 1) * (d * b)) % p = 0 := by
    rcases hp with rfl | rfl
    · interval_cases a <;> interval_cases b
      · omega
      · exact ⟨1, 1, by decide, by decide⟩
      · exact ⟨1, 0, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide⟩
    · refine ⟨((((a * a + 4 * (a * b) + b * b) % 5) ^ 3 % 5) * (a + 4 * b)) % 5,
              ((((a * a + 4 * (a * b) + b * b) % 5) ^ 3 % 5) * (4 * b)) % 5, ?_, ?_⟩
      · interval_cases a <;> interval_cases b <;> first | exact absurd hnz (by decide) | decide
      · interval_cases a <;> interval_cases b <;> first | exact absurd hnz (by decide) | decide
  rcases hex with ⟨c, d, h1, h0⟩
  have h := congrArg (em.smul c d) hm
  rw [em.smul_zero_right, em.smul_mul_mod hp0, h1, h0, em.smul_one] at h
  exact h

/-- Extend scalars on a `p`-torsion group `A₀` to `A₀ × A₀` with `Z(x, y) = (-y, x - y)`. -/
def extendTrivial {p : ℕ} {A₀ : Type*} [AddCommGroup A₀] (htor : ∀ x : A₀, p • x = 0) :
    EisModP p (A₀ × A₀) where
  tor x := by ext <;> exact htor _
  Z := {
    toFun := fun x => (-x.2, x.1 - x.2)
    map_zero' := by ext <;> simp
    map_add' := fun x y => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  }
  poly x := by
    ext
    · change x.1 + (-x.2) + (-(x.1 - x.2)) = 0; abel
    · change x.2 + (x.1 - x.2) + ((-x.2) - (x.1 - x.2)) = 0; abel

end EisModP

/-- In characteristic `p ∈ {2, 5}`, `3` is bijective on any `p`-torsion group `A`. -/
theorem mulBij_three_of_tor_two_or_five {p : ℕ} (hp : p = 2 ∨ p = 5) {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) : MulBij A 3 := by
  rcases hp with rfl | rfl
  · have h3 : ∀ a : A, 3 • a = a := fun a => by
      calc 3 • a = 2 • a + a := by abel
        _ = 0 + a := by rw [htor]
        _ = a := zero_add a
    exact ⟨fun x y h => by simpa [h3] using h, fun y => ⟨y, h3 y⟩⟩
  · have h23 : ∀ a : A, 2 • (3 • a) = a := fun a => by
      calc 2 • (3 • a) = 5 • a + a := by abel
        _ = 0 + a := by rw [htor]
        _ = a := zero_add a
    have h32 : ∀ a : A, 3 • (2 • a) = a := fun a => by
      calc 3 • (2 • a) = 5 • a + a := by abel
        _ = 0 + a := by rw [htor]
        _ = a := zero_add a
    exact ⟨fun x y h => by have := congrArg (2 • ·) h; simpa [h23] using this,
           fun y => ⟨2 • y, h32 y⟩⟩

/-- Equivariant embedding for `p ∈ {2, 5}`: `A ↪ (A₀ × A₀) × A₁` where both factors
are `EisModP p` modules, `C₃` acts trivially on `A₀ × A₀` and via `Z` on `A₁`. -/
theorem exists_quadratic_embedding {p : ℕ} (hp : p = 2 ∨ p = 5) {A : Type u} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) (act : C3Action A) :
    ∃ (A₀ A₁ : Type u) (_ : AddCommGroup A₀) (_ : AddCommGroup A₁)
      (_ : EisModP p A₀) (em₁ : EisModP p A₁) (act₁ : C3Action A₁)
      (f : C3Action.Hom act ((C3Action.trivial A₀).prod act₁)),
      Function.Injective f.toAddMonoidHom ∧
      act₁.toFun = em₁.Z ∧
      (∀ x : A₁, ∃ t : A₁, x + t - act₁.toFun t = 0) := by
  have h3 := mulBij_three_of_tor_two_or_five hp htor
  obtain ⟨f0, hf0_inj, hconj⟩ := exists_split_of_mulBij_three act h3
  let A₀ := fixedSubgroup act × fixedSubgroup act
  let A₁ := compSubgroup act
  have htor0 : ∀ x : fixedSubgroup act, p • x = 0 := fun x => by ext; exact htor x.1
  have htor1 : ∀ x : A₁, p • x = 0 := fun x => by ext; exact htor x.1
  let em₀ : EisModP p A₀ := EisModP.extendTrivial htor0
  let em₁ : EisModP p A₁ := {
    tor := htor1
    Z := (compAction act).toFun
    poly := fun x => by ext; exact x.2
  }
  let emb0 : fixedSubgroup act →+ A₀ := {
    toFun := fun x => (x, 0)
    map_zero' := rfl
    map_add' := fun x y => Prod.ext rfl (add_zero (0 : fixedSubgroup act)).symm
  }
  let fFull : A →+ A₀ × A₁ :=
    (AddMonoidHom.prodMap emb0 (AddMonoidHom.id A₁)).comp f0.toAddMonoidHom
  refine ⟨A₀, A₁, inferInstance, inferInstance, em₀, em₁, compAction act,
    ⟨fFull, ?_⟩, ?_, rfl, hconj⟩
  · intro a
    have hmap := f0.map_action a
    ext
    · exact congrArg (fun z => z.1.1) hmap
    · rfl
    · exact congrArg (fun z => z.2.1) hmap
  · intro x y hxy
    apply hf0_inj
    ext
    · exact congrArg (fun z => z.1.1.1) hxy
    · exact congrArg (fun z => z.2.1) hxy

/-! ## Decomposition 3: Split primes `p ∈ {7, 13, 19, 31}` (Lagrange idempotents) -/

/-- Primitive cube root of unity `ω` and inverse of `3` modulo `p ∈ {7, 13, 19, 31}`. -/
def splitOmega : ℕ → ℕ
  | 7 => 2
  | 13 => 3
  | 19 => 7
  | 31 => 5
  | _ => 1

def splitInv3 : ℕ → ℕ
  | 7 => 5
  | 13 => 9
  | 19 => 13
  | 31 => 21
  | _ => 1

/-- Scalar `C₃`-action `T a = ω • a` on a `p`-torsion group `A` when `ω³ ≡ 1 (mod p)`. -/
def scalarAction {p ω : ℕ} {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) (hcube : (ω * ω * ω) % p = 1) : C3Action A where
  toFun := {
    toFun := fun a => ω • a
    map_zero' := smul_zero ω
    map_add' := fun x y => smul_add ω x y
  }
  cube a := by
    change ω • (ω • (ω • a)) = a
    have hmul : ω • (ω • (ω • a)) = (ω * ω * ω) • a := by
      rw [← mul_nsmul', ← mul_nsmul', mul_assoc]
    rw [hmul]
    have hdiv := Nat.div_add_mod (ω * ω * ω) p
    calc (ω * ω * ω) • a = (p * (ω * ω * ω / p) + (ω * ω * ω) % p) • a := by rw [hdiv]
      _ = (p * (ω * ω * ω / p)) • a + ((ω * ω * ω) % p) • a := add_nsmul _ _ _
      _ = 0 + 1 • a := by rw [mul_comm, mul_nsmul', htor, smul_zero, hcube]
      _ = a := by simp

theorem nsmul_mod_eq {p : ℕ} {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) (k : ℕ) (a : A) : (k % p) • a = k • a := by
  have hdiv := Nat.div_add_mod k p
  calc (k % p) • a = (p * (k / p)) • a + (k % p) • a := by
        rw [mul_comm, mul_nsmul', htor, smul_zero, zero_add]
    _ = (p * (k / p) + k % p) • a := (add_nsmul _ _ _).symm
    _ = k • a := by rw [hdiv]

/-- Equivariant embedding for `p ∈ {7, 13, 19, 31}`: `A ↪ A × A × A` into the three
eigenspaces with scalar multipliers `1`, `ω`, `ω²` via Lagrange idempotents, together
with conjugation zeroing the `ω`- and `ω²`-coordinates of the first exponent-`1` chord. -/
theorem exists_triple_embedding {p : ℕ} (hp : p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31)
    {A : Type*} [AddCommGroup A] (htor : ∀ a : A, p • a = 0) (act : C3Action A) :
    let ω := splitOmega p
    let ω2 := (ω * ω) % p
    have hcube1 : (ω * ω * ω) % p = 1 := by
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    have hcube2 : (ω2 * ω2 * ω2) % p = 1 := by
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    let act₃ : C3Action (A × A × A) :=
      (C3Action.trivial A).prod
        ((scalarAction htor hcube1).prod (scalarAction htor hcube2))
    ∃ (f : C3Action.Hom act act₃),
      Function.Injective f.toAddMonoidHom ∧
      (∀ x₁ x₂ : A, ∃ t₁ t₂ : A,
        x₁ + t₁ - ω • t₁ = 0 ∧ x₂ + t₂ - ω2 • t₂ = 0) := by
  intro ω ω2 hcube1 hcube2 act₃
  let inv3 := splitInv3 p
  have h3inv : (3 * inv3) % p = 1 := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hsum_w : (1 + ω + ω2) % p = 0 := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hw_w2 : (ω * ω2) % p = 1 := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hw2_w2 : (ω2 * ω2) % p = ω := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hw_w : (ω * ω) % p = ω2 := rfl
  let e0 : A →+ A := {
    toFun := fun a => inv3 • (a + act.toFun a + act.toFun (act.toFun a))
    map_zero' := by simp
    map_add' := fun x y => by simp only [map_add, smul_add]; abel
  }
  let e1 : A →+ A := {
    toFun := fun a => inv3 • (a + ω2 • act.toFun a + ω • act.toFun (act.toFun a))
    map_zero' := by simp
    map_add' := fun x y => by simp only [map_add, smul_add]; abel
  }
  let e2 : A →+ A := {
    toFun := fun a => inv3 • (a + ω • act.toFun a + ω2 • act.toFun (act.toFun a))
    map_zero' := by simp
    map_add' := fun x y => by simp only [map_add, smul_add]; abel
  }
  let fHom : A →+ A × A × A := {
    toFun := fun a => (e0 a, e1 a, e2 a)
    map_zero' := by ext <;> simp
    map_add' := fun x y => by ext <;> simp [map_add]
  }
  have hnsmul_zero : ∀ (k : ℕ) (a : A), k % p = 0 → k • a = 0 := by
    intro k a hk
    rw [← nsmul_mod_eq htor k a, hk, zero_smul]
  refine ⟨⟨fHom, ?_⟩, ?_, ?_⟩
  · intro a
    ext
    · change inv3 • (act.toFun a + act.toFun (act.toFun a) + act.toFun (act.toFun (act.toFun a))) =
        inv3 • (a + act.toFun a + act.toFun (act.toFun a))
      rw [act.cube]
      congr 1; abel
    · change inv3 • (act.toFun a + ω2 • act.toFun (act.toFun a) + ω • act.toFun (act.toFun (act.toFun a))) =
        ω • (inv3 • (a + ω2 • act.toFun a + ω • act.toFun (act.toFun a)))
      rw [act.cube]
      have hcomm : ω • (inv3 • (a + ω2 • act.toFun a + ω • act.toFun (act.toFun a))) =
          inv3 • (ω • a + (ω * ω2) • act.toFun a + (ω * ω) • act.toFun (act.toFun a)) := by
        simp only [smul_add, ← mul_nsmul']
        rw [show ω * inv3 = inv3 * ω by ring,
            show ω * (inv3 * ω2) = inv3 * (ω * ω2) by ring,
            show ω * (inv3 * ω) = inv3 * (ω * ω) by ring]
      rw [hcomm]
      have h1 : (ω * ω2) • act.toFun a = act.toFun a := by
        rw [← nsmul_mod_eq htor (ω * ω2), hw_w2, one_smul]
      have h2 : (ω * ω) • act.toFun (act.toFun a) = ω2 • act.toFun (act.toFun a) := by
        rw [← nsmul_mod_eq htor (ω * ω), hw_w]
      rw [h1, h2]
      congr 1; abel
    · change inv3 • (act.toFun a + ω • act.toFun (act.toFun a) + ω2 • act.toFun (act.toFun (act.toFun a))) =
        ω2 • (inv3 • (a + ω • act.toFun a + ω2 • act.toFun (act.toFun a)))
      rw [act.cube]
      have hcomm : ω2 • (inv3 • (a + ω • act.toFun a + ω2 • act.toFun (act.toFun a))) =
          inv3 • (ω2 • a + (ω2 * ω) • act.toFun a + (ω2 * ω2) • act.toFun (act.toFun a)) := by
        simp only [smul_add, ← mul_nsmul']
        rw [show ω2 * inv3 = inv3 * ω2 by ring,
            show ω2 * (inv3 * ω) = inv3 * (ω2 * ω) by ring,
            show ω2 * (inv3 * ω2) = inv3 * (ω2 * ω2) by ring]
      rw [hcomm]
      have h1 : (ω2 * ω) • act.toFun a = act.toFun a := by
        rw [mul_comm, ← nsmul_mod_eq htor (ω * ω2), hw_w2, one_smul]
      have h2 : (ω2 * ω2) • act.toFun (act.toFun a) = ω • act.toFun (act.toFun a) := by
        rw [← nsmul_mod_eq htor (ω2 * ω2), hw2_w2]
      rw [h1, h2]
      congr 1; abel
  · have hsum : ∀ a : A, e0 a + e1 a + e2 a = a := by
      intro a
      change inv3 • (a + act.toFun a + act.toFun (act.toFun a)) +
          inv3 • (a + ω2 • act.toFun a + ω • act.toFun (act.toFun a)) +
          inv3 • (a + ω • act.toFun a + ω2 • act.toFun (act.toFun a)) = a
      have hcomb : inv3 • (a + act.toFun a + act.toFun (act.toFun a)) +
          inv3 • (a + ω2 • act.toFun a + ω • act.toFun (act.toFun a)) +
          inv3 • (a + ω • act.toFun a + ω2 • act.toFun (act.toFun a)) =
          (3 * inv3) • a + inv3 • ((1 + ω + ω2) • act.toFun a) +
            inv3 • ((1 + ω + ω2) • act.toFun (act.toFun a)) := by
        simp only [smul_add, ← mul_nsmul']
        have h3a : inv3 • a + inv3 • a + inv3 • a = (3 * inv3) • a := by
          rw [show (3 * inv3) = inv3 + inv3 + inv3 by omega, add_nsmul, add_nsmul]
        have hwa : inv3 • act.toFun a + (inv3 * ω2) • act.toFun a + (inv3 * ω) • act.toFun a =
            (inv3 * (1 + ω + ω2)) • act.toFun a := by
          rw [show inv3 * (1 + ω + ω2) = inv3 + inv3 * ω2 + inv3 * ω by ring,
            add_nsmul, add_nsmul]
        have hw2a : inv3 • act.toFun (act.toFun a) + (inv3 * ω) • act.toFun (act.toFun a) +
              (inv3 * ω2) • act.toFun (act.toFun a) =
            (inv3 * (1 + ω + ω2)) • act.toFun (act.toFun a) := by
          rw [show inv3 * (1 + ω + ω2) = inv3 + inv3 * ω + inv3 * ω2 by ring,
            add_nsmul, add_nsmul]
        calc inv3 • a + inv3 • act.toFun a + inv3 • act.toFun (act.toFun a) +
              (inv3 • a + (inv3 * ω2) • act.toFun a + (inv3 * ω) • act.toFun (act.toFun a)) +
              (inv3 • a + (inv3 * ω) • act.toFun a + (inv3 * ω2) • act.toFun (act.toFun a))
            = (inv3 • a + inv3 • a + inv3 • a) +
              (inv3 • act.toFun a + (inv3 * ω2) • act.toFun a + (inv3 * ω) • act.toFun a) +
              (inv3 • act.toFun (act.toFun a) + (inv3 * ω) • act.toFun (act.toFun a) +
                (inv3 * ω2) • act.toFun (act.toFun a)) := by abel
          _ = (3 * inv3) • a + (inv3 * (1 + ω + ω2)) • act.toFun a +
              (inv3 * (1 + ω + ω2)) • act.toFun (act.toFun a) := by rw [h3a, hwa, hw2a]
      rw [hcomb, hnsmul_zero _ _ hsum_w, smul_zero, hnsmul_zero _ _ hsum_w, smul_zero,
        add_zero, add_zero, ← nsmul_mod_eq htor (3 * inv3), h3inv, one_smul]
    intro x y hxy
    have h0 : e0 x = e0 y := congrArg Prod.fst hxy
    have h1 : e1 x = e1 y := congrArg (fun z => z.2.1) hxy
    have h2 : e2 x = e2 y := congrArg (fun z => z.2.2) hxy
    rw [← hsum x, ← hsum y, h0, h1, h2]
  · intro x₁ x₂
    have hex1 : ∃ c₁ : ℕ, (1 + c₁ * (1 + (p - 1) * ω)) % p = 0 := by
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨1, by decide⟩
      · exact ⟨7, by decide⟩
      · exact ⟨16, by decide⟩
      · exact ⟨8, by decide⟩
    have hex2 : ∃ c₂ : ℕ, (1 + c₂ * (1 + (p - 1) * ω2)) % p = 0 := by
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨5, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨22, by decide⟩
    rcases hex1 with ⟨c₁, hc₁⟩
    rcases hex2 with ⟨c₂, hc₂⟩
    have hp0 : 0 < p := by rcases hp with rfl | rfl | rfl | rfl <;> omega
    have hneg : ∀ y : A, (p - 1) • y = -y := by
      intro y
      have h1 : (p - 1) • y + y = 0 := by
        calc (p - 1) • y + y = ((p - 1) + 1) • y := by rw [add_nsmul, one_smul]
          _ = p • y := by rw [Nat.sub_add_cancel hp0]
          _ = 0 := htor y
      exact eq_neg_of_add_eq_zero_left h1
    refine ⟨c₁ • x₁, c₂ • x₂, ?_, ?_⟩
    · calc x₁ + c₁ • x₁ - ω • (c₁ • x₁)
          = x₁ + c₁ • x₁ + (p - 1) • (ω • (c₁ • x₁)) := by rw [hneg]; abel
        _ = (1 + c₁ + (p - 1) * (ω * c₁)) • x₁ := by
            simp only [add_nsmul, one_smul, ← mul_nsmul']
        _ = (1 + c₁ * (1 + (p - 1) * ω)) • x₁ := by congr 1; ring
        _ = 0 := hnsmul_zero _ _ hc₁
    · calc x₂ + c₂ • x₂ - ω2 • (c₂ • x₂)
          = x₂ + c₂ • x₂ + (p - 1) • (ω2 • (c₂ • x₂)) := by rw [hneg]; abel
        _ = (1 + c₂ + (p - 1) * (ω2 * c₂)) • x₂ := by
            simp only [add_nsmul, one_smul, ← mul_nsmul']
        _ = (1 + c₂ * (1 + (p - 1) * ω2)) • x₂ := by congr 1; ring
        _ = 0 := hnsmul_zero _ _ hc₂

/-! ## Decomposition 4: Characteristic `3` (regular `3 × 3` Jordan block `J₃`) -/

/-- The `3 × 3` Jordan block action `J₃(x, y, z) = (x + y, y + z, z)` on `A × A × A`
for any `3`-torsion abelian group `A`. -/
def jordan3Action {A : Type*} [AddCommGroup A] (htor : ∀ a : A, 3 • a = 0) :
    C3Action (A × A × A) where
  toFun := {
    toFun := fun x => (x.1 + x.2.1, x.2.1 + x.2.2, x.2.2)
    map_zero' := by ext <;> simp
    map_add' := fun x y => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  }
  cube x := by
    ext
    · change (x.1 + x.2.1 + (x.2.1 + x.2.2)) + (x.2.1 + x.2.2 + x.2.2) = x.1
      calc (x.1 + x.2.1 + (x.2.1 + x.2.2)) + (x.2.1 + x.2.2 + x.2.2)
          = x.1 + 3 • x.2.1 + 3 • x.2.2 := by abel
        _ = x.1 + 0 + 0 := by rw [htor, htor]
        _ = x.1 := by simp
    · change (x.2.1 + x.2.2) + x.2.2 + x.2.2 = x.2.1
      calc (x.2.1 + x.2.2) + x.2.2 + x.2.2 = x.2.1 + 3 • x.2.2 := by abel
        _ = x.2.1 := by rw [htor, add_zero]
    · rfl

/-- Equivariant embedding for characteristic `3`: `a ↦ (a, (T - I)a, (T - I)²a)` embeds
any `3`-torsion `C₃`-module into `(A × A × A, J₃)`, and conjugation by `(0, x, y)`
zeros the first two coordinates of the first exponent-`1` chord. -/
theorem exists_jordan3_embedding {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, 3 • a = 0) (act : C3Action A) :
    ∃ (f : C3Action.Hom act (jordan3Action htor)),
      Function.Injective f.toAddMonoidHom ∧
      (∀ x : A × A × A, ∃ t : A × A × A,
        (x + t - (jordan3Action htor).toFun t).1 = 0 ∧
        (x + t - (jordan3Action htor).toFun t).2.1 = 0) := by
  let N : A →+ A := {
    toFun := fun a => act.toFun a - a
    map_zero' := by simp
    map_add' := fun x y => by simp only [map_add]; abel
  }
  have hN3 : ∀ a : A, N (N (N a)) = 0 := by
    intro a
    change act.toFun (act.toFun (act.toFun a - a) - (act.toFun a - a)) -
      (act.toFun (act.toFun a - a) - (act.toFun a - a)) = 0
    simp only [map_sub, act.cube]
    calc a - act.toFun (act.toFun a) - (act.toFun (act.toFun a) - act.toFun a) -
          (act.toFun (act.toFun a) - act.toFun a - (act.toFun a - a))
        = 3 • act.toFun a - 3 • act.toFun (act.toFun a) := by abel
      _ = 0 := by rw [htor, htor, sub_self]
  let fHom : A →+ A × A × A := {
    toFun := fun a => (a, N a, N (N a))
    map_zero' := by ext <;> simp
    map_add' := fun x y => by ext <;> simp [map_add]
  }
  refine ⟨⟨fHom, ?_⟩, ?_, ?_⟩
  · intro a
    ext
    · change act.toFun a = a + (act.toFun a - a)
      abel
    · change N (act.toFun a) = N a + N (N a)
      change act.toFun (act.toFun a) - act.toFun a =
        (act.toFun a - a) + (act.toFun (act.toFun a - a) - (act.toFun a - a))
      simp only [map_sub]; abel
    · change N (N (act.toFun a)) = N (N a)
      have hNT : ∀ b : A, N (act.toFun b) = act.toFun (N b) := fun b => by
        change act.toFun (act.toFun b) - act.toFun b = act.toFun (act.toFun b - b)
        rw [map_sub]
      have h1 : N (N (act.toFun a)) - N (N a) = N (N (N a)) := by
        rw [hNT, hNT]
        rfl
      exact sub_eq_zero.1 (h1.trans (hN3 a))
  · intro x y hxy
    exact congrArg Prod.fst hxy
  · intro x
    refine ⟨(0, x.1, x.2.1), ?_, ?_⟩
    · change x.1 + 0 - (0 + x.1) = 0; abel
    · change x.2.1 + x.1 - (x.1 + x.2.1) = 0; abel

end EGLinearC3
