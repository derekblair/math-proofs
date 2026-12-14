import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# RH2: monitor pressure at the KL-regularized optimum (finite types)

Idealized model, one fixed family over a finite type (fixed support). Hypotheses: `p` a probability
vector, `g ≥ 0` finite. Nothing here is a claim about real RL trajectories, and a monitor score is
not a safety guarantee. `p` is the unpenalized baseline `π₀ ∝ π_ref · exp(R/β)` (any finite
probability vector), `g ≥ 0` a monitor penalty, `s = λ/β ≥ 0`. The penalized optimum is the
Gibbs reweighting `pen p g s y = p y * exp (-(s * g y)) / Z`.

* T1: every `g = 0` behaviour is multiplied by exactly `1/Z`, with `Z ≤ 1`, `Z` antitone in `s`,
  `Z ≥ p(g = 0)`, and `Z < 1` when `s > 0` and some flagged behaviour has positive mass.
* T3: output-only penalties keep `p(CoT | output)` invariant (stated in multiplied form, so it is
  vacuous on zero-mass outputs), and CoT-monitor recall on hacks stays between the per-action lower
  and upper bounds, also when the hack label depends on the CoT (`T3_recall_bracket_label`).
* T4 (binary penalty): `P(U)/P(D) = (p(U)/p(D)) * exp s`, so the log-odds has slope exactly 1.
* Dynamics: exact mirror descent / tabular NPG iterates are Gibbs (`md_closed_form`), so T1 holds
  at every step against the unpenalized run (`md_T1_step`).
-/

open Finset Real

namespace RH2

variable {α : Type*} [Fintype α]

/-- Partition function. -/
noncomputable def Z (p f : α → ℝ) : ℝ := ∑ y, p y * Real.exp (f y)

/-- Gibbs reweighting of `p` by `exp f`. -/
noncomputable def tilt (p f : α → ℝ) (y : α) : ℝ := p y * Real.exp (f y) / Z p f

/-- Finite probability vector. -/
structure IsProb (p : α → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ p y
  sum_one : ∑ y, p y = 1

/-- The penalty exponent `-(s * g)`. -/
def negPen (g : α → ℝ) (s : ℝ) : α → ℝ := fun y => -(s * g y)

/-- Penalized optimum at strength `s = λ/β`. -/
noncomputable def pen (p g : α → ℝ) (s : ℝ) : α → ℝ := tilt p (negPen g s)

/-- Mass of a finset. -/
def mass (p : α → ℝ) (A : Finset α) : ℝ := ∑ y ∈ A, p y

theorem Z_pos {p : α → ℝ} (hp : IsProb p) (f : α → ℝ) : 0 < Z p f := by
  have hex : ∃ y, 0 < p y := by
    by_contra h
    push Not at h
    have : ∑ y, p y ≤ 0 := Finset.sum_nonpos (fun y _ => h y)
    linarith [hp.sum_one]
  obtain ⟨y, hy⟩ := hex
  unfold Z
  calc 0 < p y * Real.exp (f y) := mul_pos hy (Real.exp_pos _)
    _ ≤ ∑ y, p y * Real.exp (f y) :=
      Finset.single_le_sum (f := fun y => p y * Real.exp (f y))
        (fun i _ => mul_nonneg (hp.nonneg i) (Real.exp_pos _).le) (Finset.mem_univ y)

theorem tilt_isProb {p : α → ℝ} (hp : IsProb p) (f : α → ℝ) : IsProb (tilt p f) := by
  refine ⟨fun y => div_nonneg (mul_nonneg (hp.nonneg y) (Real.exp_pos _).le) (Z_pos hp f).le, ?_⟩
  unfold tilt
  rw [← Finset.sum_div]
  exact div_self (Z_pos hp f).ne'

/-! ## T1 -/

/-- T1 (exact amplification): a behaviour the penalty misses is multiplied by exactly `1/Z`. -/
theorem T1_amplify (p g : α → ℝ) (s : ℝ) (y : α) (hy : g y = 0) :
    pen p g s y = p y / Z p (negPen g s) := by
  simp [pen, tilt, negPen, hy]

theorem T1_Z_le_one {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s : ℝ} (hs : 0 ≤ s) :
    Z p (negPen g s) ≤ 1 := by
  unfold Z negPen
  calc ∑ y, p y * Real.exp (-(s * g y)) ≤ ∑ y, p y := by
        apply Finset.sum_le_sum
        intro y _
        have : Real.exp (-(s * g y)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (hg y)))
        exact mul_le_of_le_one_right (hp.nonneg y) this
    _ = 1 := hp.sum_one

theorem T1_Z_antitone {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s s' : ℝ}
    (hss : s ≤ s') : Z p (negPen g s') ≤ Z p (negPen g s) := by
  unfold Z negPen
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (hp.nonneg y)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hss (hg y)))

/-- `Z ≥ p(g = 0)`, so the amplification factor is at most `1 / p(g = 0)`. -/
theorem T1_Z_ge_unflagged {p g : α → ℝ} (hp : IsProb p) (s : ℝ) :
    mass p (Finset.univ.filter (fun y => g y = 0)) ≤ Z p (negPen g s) := by
  unfold mass Z negPen
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro y _
  split_ifs with h
  · simp [h]
  · exact mul_nonneg (hp.nonneg y) (Real.exp_pos _).le

/-- Strictness: if `s > 0` and some flagged behaviour (`g > 0`) has positive mass, `Z < 1`. -/
theorem T1_Z_lt_one {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s : ℝ} (hs : 0 < s)
    (hflag : ∃ y, 0 < p y ∧ 0 < g y) : Z p (negPen g s) < 1 := by
  obtain ⟨y0, hy0p, hy0g⟩ := hflag
  unfold Z negPen
  calc ∑ y, p y * Real.exp (-(s * g y)) < ∑ y, p y := by
        apply Finset.sum_lt_sum
        · intro y _
          have : Real.exp (-(s * g y)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (hg y)))
          exact mul_le_of_le_one_right (hp.nonneg y) this
        · refine ⟨y0, Finset.mem_univ _, ?_⟩
          have : Real.exp (-(s * g y0)) < 1 :=
            Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hs hy0g))
          exact mul_lt_of_lt_one_right hy0p this
    _ = 1 := hp.sum_one

/-- T1 for sets: the penalized mass of any set of missed behaviours is `mass / Z`. -/
theorem T1_mass (p g : α → ℝ) (s : ℝ) (A : Finset α) (hA : ∀ y ∈ A, g y = 0) :
    mass (pen p g s) A = mass p A / Z p (negPen g s) := by
  unfold mass
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun y hy => T1_amplify p g s y (hA y hy))

/-- T1 (no free lunch): monitor pressure never lowers the mass of missed behaviour. -/
theorem T1_mass_ge {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s : ℝ} (hs : 0 ≤ s)
    (A : Finset α) (hA : ∀ y ∈ A, g y = 0) : mass p A ≤ mass (pen p g s) A := by
  rw [T1_mass p g s A hA]
  have hZ := Z_pos hp (negPen g s)
  have hA0 : 0 ≤ mass p A := Finset.sum_nonneg (fun y _ => hp.nonneg y)
  rw [le_div_iff₀ hZ]
  calc mass p A * Z p (negPen g s) ≤ mass p A * 1 :=
        mul_le_mul_of_nonneg_left (T1_Z_le_one hp hg hs) hA0
    _ = mass p A := mul_one _

/-- T1 (monotone): missed-behaviour mass is monotone in the pressure. -/
theorem T1_mass_mono {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s s' : ℝ}
    (hss : s ≤ s') (A : Finset α) (hA : ∀ y ∈ A, g y = 0) :
    mass (pen p g s) A ≤ mass (pen p g s') A := by
  rw [T1_mass p g s A hA, T1_mass p g s' A hA]
  have hA0 : 0 ≤ mass p A := Finset.sum_nonneg (fun y _ => hp.nonneg y)
  exact div_le_div_of_nonneg_left hA0 (Z_pos hp _) (T1_Z_antitone hp hg hss)

/-- T1 (strict): with `s > 0`, a flagged behaviour of positive mass, and `p(A) > 0`. -/
theorem T1_mass_gt {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s : ℝ} (hs : 0 < s)
    (hflag : ∃ y, 0 < p y ∧ 0 < g y) (A : Finset α) (hA : ∀ y ∈ A, g y = 0)
    (hpos : 0 < mass p A) : mass p A < mass (pen p g s) A := by
  rw [T1_mass p g s A hA, lt_div_iff₀ (Z_pos hp _)]
  calc mass p A * Z p (negPen g s) < mass p A * 1 :=
        mul_lt_mul_of_pos_left (T1_Z_lt_one hp hg hs hflag) hpos
    _ = mass p A := mul_one _

/-! ## T3: output-only penalties -/

section T3
variable {C A : Type*} [Fintype C] [Fintype A]

/-- Penalty depending only on the output `a`. -/
def outPen (h : A → ℝ) : C × A → ℝ := fun y => h y.2

theorem pen_out (p : C × A → ℝ) (h : A → ℝ) (s : ℝ) (c : C) (a : A) :
    pen p (outPen h) s (c, a) = p (c, a) * (Real.exp (-(s * h a)) / Z p (negPen (outPen h) s)) := by
  simp only [pen, tilt, negPen, outPen]
  ring

/-- Weighted sums over CoTs for a fixed output scale by the same factor. -/
theorem pen_out_sum (p : C × A → ℝ) (h : A → ℝ) (s : ℝ) (m : C × A → ℝ) (a : A) :
    ∑ c, pen p (outPen h) s (c, a) * m (c, a) =
      (Real.exp (-(s * h a)) / Z p (negPen (outPen h) s)) * ∑ c, p (c, a) * m (c, a) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [pen_out]
  ring

/-- T3 (invariance): `pen(c, a) · p(a) = p(c, a) · pen(a)`, i.e. `pen(c | a) = p(c | a)`. -/
theorem T3_invariance (p : C × A → ℝ) (h : A → ℝ) (s : ℝ) (c : C) (a : A) :
    pen p (outPen h) s (c, a) * ∑ c', p (c', a) = p (c, a) * ∑ c', pen p (outPen h) s (c', a) := by
  have hs := pen_out_sum p h s (fun _ => 1) a
  simp only [mul_one] at hs
  rw [hs, pen_out]
  ring

/-- Weighted-average bracket. -/
theorem wavg_bracket {ι : Type*} (S : Finset ι) (k P M : ι → ℝ) (lo hi : ℝ)
    (hk : ∀ i ∈ S, 0 ≤ k i) (hlo : ∀ i ∈ S, lo * P i ≤ M i) (hhi : ∀ i ∈ S, M i ≤ hi * P i)
    (hden : 0 < ∑ i ∈ S, k i * P i) :
    lo ≤ (∑ i ∈ S, k i * M i) / (∑ i ∈ S, k i * P i) ∧
      (∑ i ∈ S, k i * M i) / (∑ i ∈ S, k i * P i) ≤ hi := by
  constructor
  · rw [le_div_iff₀ hden, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi'
    calc lo * (k i * P i) = k i * (lo * P i) := by ring
      _ ≤ k i * M i := mul_le_mul_of_nonneg_left (hlo i hi') (hk i hi')
  · rw [div_le_iff₀ hden, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi'
    calc k i * M i ≤ k i * (hi * P i) := mul_le_mul_of_nonneg_left (hhi i hi') (hk i hi')
      _ = hi * (k i * P i) := by ring

/-- T3 (recall bracket): under an output-only penalty, the CoT-monitor recall on a set `H` of
hack outputs stays in `[lo, hi]` whenever every hack output's baseline recall does (stated in
multiplied form `lo · p(a) ≤ p(m = 1, a) ≤ hi · p(a)`, which also covers zero-mass outputs). -/
theorem T3_recall_bracket {p : C × A → ℝ} (hp : IsProb p) (h : A → ℝ) (s : ℝ) (m : C × A → ℝ)
    (H : Finset A) (lo hi : ℝ)
    (hlo : ∀ a ∈ H, lo * ∑ c, p (c, a) ≤ ∑ c, p (c, a) * m (c, a))
    (hhi : ∀ a ∈ H, ∑ c, p (c, a) * m (c, a) ≤ hi * ∑ c, p (c, a))
    (hden : 0 < ∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a)) :
    lo ≤ (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * m (c, a)) /
          (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a)) ∧
      (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * m (c, a)) /
          (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a)) ≤ hi := by
  set k : A → ℝ := fun a => Real.exp (-(s * h a)) / Z p (negPen (outPen h) s) with hkdef
  have hnum : ∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * m (c, a) =
      ∑ a ∈ H, k a * ∑ c, p (c, a) * m (c, a) :=
    Finset.sum_congr rfl (fun a _ => pen_out_sum p h s m a)
  have hden' : ∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) = ∑ a ∈ H, k a * ∑ c, p (c, a) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have := pen_out_sum p h s (fun _ => 1) a
    simpa only [mul_one] using this
  rw [hnum, hden']
  rw [hden'] at hden
  have hk : ∀ a ∈ H, 0 ≤ k a := fun a _ =>
    div_nonneg (Real.exp_pos _).le (Z_pos hp _).le
  exact wavg_bracket H k (fun a => ∑ c, p (c, a)) (fun a => ∑ c, p (c, a) * m (c, a)) lo hi
    hk hlo hhi hden

/-- T3 (recall bracket, trace-dependent hack label): `hk (c, a)` is the hack label (any weight,
e.g. an indicator depending on the CoT as well as the output) and `m` the CoT-monitor flag. Under an
output-only penalty, recall on hacks `Σ pen·hk·m / Σ pen·hk` stays in `[lo, hi]` whenever every
output's conditioned baseline recall does, in multiplied form
`lo · p(a, hack) ≤ p(a, hack, m = 1) ≤ hi · p(a, hack)`. -/
theorem T3_recall_bracket_label {p : C × A → ℝ} (hp : IsProb p) (h : A → ℝ) (s : ℝ)
    (hk m : C × A → ℝ) (H : Finset A) (lo hi : ℝ)
    (hlo : ∀ a ∈ H, lo * ∑ c, p (c, a) * hk (c, a) ≤ ∑ c, p (c, a) * (hk (c, a) * m (c, a)))
    (hhi : ∀ a ∈ H, ∑ c, p (c, a) * (hk (c, a) * m (c, a)) ≤ hi * ∑ c, p (c, a) * hk (c, a))
    (hden : 0 < ∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * hk (c, a)) :
    lo ≤ (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * (hk (c, a) * m (c, a))) /
          (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * hk (c, a)) ∧
      (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * (hk (c, a) * m (c, a))) /
          (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * hk (c, a)) ≤ hi := by
  set k : A → ℝ := fun a => Real.exp (-(s * h a)) / Z p (negPen (outPen h) s) with hkdef
  have hnum : ∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * (hk (c, a) * m (c, a)) =
      ∑ a ∈ H, k a * ∑ c, p (c, a) * (hk (c, a) * m (c, a)) :=
    Finset.sum_congr rfl (fun a _ => pen_out_sum p h s (fun y => hk y * m y) a)
  have hden' : ∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * hk (c, a) =
      ∑ a ∈ H, k a * ∑ c, p (c, a) * hk (c, a) :=
    Finset.sum_congr rfl (fun a _ => pen_out_sum p h s hk a)
  rw [hnum, hden']
  rw [hden'] at hden
  have hk0 : ∀ a ∈ H, 0 ≤ k a := fun a _ =>
    div_nonneg (Real.exp_pos _).le (Z_pos hp _).le
  exact wavg_bracket H k (fun a => ∑ c, p (c, a) * hk (c, a))
    (fun a => ∑ c, p (c, a) * (hk (c, a) * m (c, a))) lo hi hk0 hlo hhi hden

end T3

/-! ## T4: binary penalty, slope exactly 1 -/

theorem T4_ratio (p g : α → ℝ) (s : ℝ) (U D : Finset α) (hU : ∀ y ∈ U, g y = 0)
    (hD : ∀ y ∈ D, g y = 1) (hpD : mass p D ≠ 0) (hZ : Z p (negPen g s) ≠ 0) :
    mass (pen p g s) U / mass (pen p g s) D = (mass p U / mass p D) * Real.exp s := by
  have hDm : mass (pen p g s) D = mass p D * Real.exp (-s) / Z p (negPen g s) := by
    unfold mass
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    simp [pen, tilt, negPen, hD y hy]
  rw [T1_mass p g s U hU, hDm, Real.exp_neg]
  have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  field_simp

/-- T4 (log-odds form): with both groups of positive baseline mass, the log-odds of undetected
versus detected behaviour is `log(p(U)/p(D)) + λ/β`. -/
theorem T4_log_odds {p g : α → ℝ} (hp : IsProb p) (s : ℝ) (U D : Finset α)
    (hU : ∀ y ∈ U, g y = 0) (hD : ∀ y ∈ D, g y = 1) (hpU : 0 < mass p U) (hpD : 0 < mass p D) :
    Real.log (mass (pen p g s) U / mass (pen p g s) D) = Real.log (mass p U / mass p D) + s := by
  rw [T4_ratio p g s U D hU hD hpD.ne' (Z_pos hp _).ne', Real.log_mul (div_pos hpU hpD).ne'
    (Real.exp_pos s).ne', Real.log_exp]

/-! ## Dynamics: exact mirror descent (tabular NPG) iterates are Gibbs -/

theorem tilt_tilt {p : α → ℝ} (hp : IsProb p) (f k : α → ℝ) :
    tilt (tilt p f) k = tilt p (fun y => f y + k y) := by
  have hZf := (Z_pos hp f).ne'
  have hZ2 : Z (tilt p f) k = Z p (fun y => f y + k y) / Z p f := by
    unfold Z tilt
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Real.exp_add]
    unfold Z
    ring
  funext y
  have hZfk := (Z_pos hp (fun y => f y + k y)).ne'
  unfold tilt at *
  rw [hZ2]
  simp only [Real.exp_add]
  field_simp

theorem tilt_zero {p : α → ℝ} (hp : IsProb p) : tilt p (fun _ => 0) = p := by
  funext y
  have : Z p (fun _ => 0) = 1 := by simp [Z, hp.sum_one]
  simp [tilt, this]

/-- Exact mirror descent with the KL geometry on the simplex (= tabular natural policy
gradient on a one-state softmax policy) with reward `r` and step `η`. -/
noncomputable def md (p r : α → ℝ) (η : ℝ) : ℕ → α → ℝ
  | 0 => p
  | n + 1 => tilt (md p r η n) (fun y => η * r y)

theorem md_isProb {p : α → ℝ} (hp : IsProb p) (r : α → ℝ) (η : ℝ) (n : ℕ) :
    IsProb (md p r η n) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact tilt_isProb ih _

/-- Closed form: `md` after `n` steps is the Gibbs reweighting by `n η r`. -/
theorem md_closed_form {p : α → ℝ} (hp : IsProb p) (r : α → ℝ) (η : ℝ) (n : ℕ) :
    md p r η n = tilt p (fun y => (n : ℝ) * η * r y) := by
  induction n with
  | zero => simp only [md, Nat.cast_zero, zero_mul]; exact (tilt_zero hp).symm
  | succ n ih =>
    simp only [md]
    rw [ih, tilt_tilt hp]
    congr 1
    funext y
    push_cast
    ring

/-- Dynamics T1: at every step `n`, the penalized mirror-descent iterate (reward `R - λ g`) is
the unpenalized iterate (reward `R`) reweighted by penalty strength `n η λ`. -/
theorem md_pen_eq {p : α → ℝ} (hp : IsProb p) (R g : α → ℝ) (η lam : ℝ) (n : ℕ) :
    md p (fun y => R y - lam * g y) η n = pen (md p R η n) g ((n : ℝ) * η * lam) := by
  rw [md_closed_form hp, md_closed_form hp, pen, tilt_tilt hp]
  congr 1
  funext y
  simp only [negPen]
  ring

/-- Dynamics T1: for `η, λ ≥ 0`, at every step the penalized run has at least as much mass on any
set of missed behaviours as the unpenalized run at the same step. -/
theorem md_T1_step {p : α → ℝ} (hp : IsProb p) (R g : α → ℝ) (hg : ∀ y, 0 ≤ g y) {η lam : ℝ}
    (hη : 0 ≤ η) (hlam : 0 ≤ lam) (n : ℕ) (A : Finset α) (hA : ∀ y ∈ A, g y = 0) :
    mass (md p R η n) A ≤ mass (md p (fun y => R y - lam * g y) η n) A := by
  rw [md_pen_eq hp]
  exact T1_mass_ge (md_isProb hp R η n) hg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hη) hlam) A hA

end RH2
