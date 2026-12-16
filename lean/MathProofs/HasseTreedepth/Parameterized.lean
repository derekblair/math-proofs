import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-parameter tractability relative to a cost model

Mathlib has no parameterized complexity, and no machine model in which running times of the
constructions here could be checked. This file sets up just enough to state the corollary of the
paper and to prove its complexity-theoretic step.

* `CostModel`: `Runs f t` says that `f` is computable within `t a` steps on input `a`. The model
  is abstract. Its closure laws (composition, pairing, projections, mapping over a list, Boolean
  negation and disjunction, divisibility in time polynomial in the bit lengths) are fields of the
  structure, so every theorem here holds in every model that satisfies them. Nothing is assumed
  as an axiom. For example, `Runs f t` can be read as: some program of a fixed machine model
  computes `f` within `O(t a + 1)` steps; the laws are then facts about that model, which are not
  proved here.
* `Parameterized`, `ParamProblem`: instances with a size and a parameter, and a yes-set.
* `FPTBound`, `FPTComputable`, `FPT`: time `f (param x) * (size x + 1)^e`.
* `FPTReduction` (many-one) and `TTReduction` (truth-table, with polynomially many queries of
  bounded parameter and size, and a combining function of polynomial time). FPT is closed under
  both (`FPTReduction.fpt`, `TTReduction.fpt`), and under a change of parameter that bounds the
  old parameter by a function of the new one (`FPT.withParam`).
* `PolyBounded`: bounded by a polynomial, with the closure lemmas used for size bounds.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-- **A cost model.** `Runs f t` says that `f` is computable, on input `a`, within `t a` steps.
The fields after `Runs` are the closure laws that the proofs use. -/
structure CostModel where
  /-- `f` is computable within the time bound `t`. -/
  Runs : {α β : Type} → (α → β) → (α → ℕ) → Prop
  /-- A larger time bound. -/
  mono {α β : Type} {f : α → β} {t t' : α → ℕ} : Runs f t → (∀ a, t a ≤ t' a) → Runs f t'
  /-- Sequential composition. -/
  comp {α β γ : Type} {f : α → β} {g : β → γ} {t : α → ℕ} {s : β → ℕ} :
    Runs f t → Runs g s → Runs (fun a => g (f a)) fun a => t a + s (f a)
  /-- Pairing. -/
  pair {α β γ : Type} {f : α → β} {g : α → γ} {t s : α → ℕ} :
    Runs f t → Runs g s → Runs (fun a => (f a, g a)) fun a => t a + s a
  /-- The first projection runs in constant time. -/
  fst {α β : Type} : ∃ c, Runs (fun q : α × β => q.1) fun _ => c
  /-- The second projection runs in constant time. -/
  snd {α β : Type} : ∃ c, Runs (fun q : α × β => q.2) fun _ => c
  /-- Mapping over a list. -/
  map {α β : Type} {f : α → β} {t : α → ℕ} :
    Runs f t → Runs (fun l : List α => l.map f) fun l => (l.map t).sum + l.length + 1
  /-- Negation runs in constant time. -/
  not : ∃ c, Runs (fun b : Bool => !b) fun _ => c
  /-- Disjunction of a list runs in linear time. -/
  any : ∃ c, Runs (fun l : List Bool => l.any id) fun l => c * (l.length + 1)
  /-- Divisibility runs in time polynomial in the bit lengths. -/
  dvd : ∃ c, Runs (fun q : ℕ × ℕ => decide (q.2 ∣ q.1)) fun q => (q.1.size + q.2.size + 1) ^ c

/-- Instances with a size and a parameter. -/
structure Parameterized where
  /-- The instances. -/
  I : Type
  /-- The size of an instance. -/
  size : I → ℕ
  /-- The parameter of an instance. -/
  param : I → ℕ

/-- A parameterized decision problem. -/
structure ParamProblem extends Parameterized where
  /-- The yes-instances. -/
  Yes : I → Prop

/-- `t` is an FPT bound: `t x ≤ f (param x) * (size x + 1)^e`. -/
def FPTBound (P : Parameterized) (t : P.I → ℕ) : Prop :=
  ∃ (f : ℕ → ℕ) (e : ℕ), ∀ x, t x ≤ f (P.param x) * (P.size x + 1) ^ e

/-- `F` is computable in FPT time. -/
def FPTComputable (M : CostModel) (P : Parameterized) {β : Type} (F : P.I → β) : Prop :=
  ∃ t, M.Runs F t ∧ FPTBound P t

/-- **Fixed-parameter tractability.** `P` is decided in FPT time. -/
def FPT (M : CostModel) (P : ParamProblem) : Prop :=
  ∃ A : P.I → Bool, (∀ x, A x = true ↔ P.Yes x) ∧ FPTComputable M P.toParameterized A

/-- The answer of `P` on `x`. -/
noncomputable def ParamProblem.answer (P : ParamProblem) (x : P.I) : Bool :=
  @decide (P.Yes x) (Classical.dec (P.Yes x))

theorem ParamProblem.answer_eq_true (P : ParamProblem) (x : P.I) :
    P.answer x = true ↔ P.Yes x := by
  unfold ParamProblem.answer
  exact @decide_eq_true_iff _ (Classical.dec _)

/-- An algorithm that decides `P` computes its answers. -/
theorem ParamProblem.eq_answer {P : ParamProblem} {A : P.I → Bool}
    (hA : ∀ x, A x = true ↔ P.Yes x) (x : P.I) : A x = P.answer x := by
  rw [Bool.eq_iff_iff, hA, P.answer_eq_true]

/-! ### Polynomial bounds -/

/-- `g` is bounded by a polynomial. -/
def PolyBounded (g : ℕ → ℕ) : Prop := ∃ C e, ∀ s, g s ≤ C * (s + 1) ^ e

theorem one_le_succ_pow (s e : ℕ) : 1 ≤ (s + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos s)

theorem succ_pow_le {s a b : ℕ} (h : a ≤ b) : (s + 1) ^ a ≤ (s + 1) ^ b :=
  Nat.pow_le_pow_right (Nat.succ_pos s) h

namespace PolyBounded

theorem const (c : ℕ) : PolyBounded fun _ => c := ⟨c, 0, fun s => by simp⟩

theorem succ_pow (e : ℕ) : PolyBounded fun s => (s + 1) ^ e := ⟨1, e, fun s => by simp⟩

theorem id : PolyBounded fun s => s := ⟨1, 1, fun s => by simp⟩

theorem mono {g g' : ℕ → ℕ} (hg : PolyBounded g) (h : ∀ s, g' s ≤ g s) : PolyBounded g' :=
  let ⟨C, e, hC⟩ := hg
  ⟨C, e, fun s => (h s).trans (hC s)⟩

theorem add {g h : ℕ → ℕ} (hg : PolyBounded g) (hh : PolyBounded h) :
    PolyBounded fun s => g s + h s := by
  obtain ⟨C, e, hC⟩ := hg
  obtain ⟨D, f, hD⟩ := hh
  refine ⟨C + D, e + f, fun s => ?_⟩
  have h1 := succ_pow_le (s := s) (Nat.le_add_right e f)
  have h2 := succ_pow_le (s := s) (Nat.le_add_left f e)
  calc g s + h s ≤ C * (s + 1) ^ e + D * (s + 1) ^ f := Nat.add_le_add (hC s) (hD s)
    _ ≤ C * (s + 1) ^ (e + f) + D * (s + 1) ^ (e + f) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (C + D) * (s + 1) ^ (e + f) := by ring

theorem mul {g h : ℕ → ℕ} (hg : PolyBounded g) (hh : PolyBounded h) :
    PolyBounded fun s => g s * h s := by
  obtain ⟨C, e, hC⟩ := hg
  obtain ⟨D, f, hD⟩ := hh
  refine ⟨C * D, e + f, fun s => ?_⟩
  calc g s * h s ≤ (C * (s + 1) ^ e) * (D * (s + 1) ^ f) := Nat.mul_le_mul (hC s) (hD s)
    _ = C * D * (s + 1) ^ (e + f) := by ring

theorem pow {g : ℕ → ℕ} (hg : PolyBounded g) (m : ℕ) : PolyBounded fun s => g s ^ m := by
  induction m with
  | zero => simpa using const 1
  | succ m ih => simpa [pow_succ] using ih.mul hg

theorem comp {g h : ℕ → ℕ} (hg : PolyBounded g) (hh : PolyBounded h) :
    PolyBounded fun s => g (h s) := by
  obtain ⟨C, e, hC⟩ := hg
  obtain ⟨D, f, hD⟩ := hh
  refine ⟨C * (D + 1) ^ e, f * e, fun s => ?_⟩
  have h1 : h s + 1 ≤ (D + 1) * (s + 1) ^ f := by
    have := hD s
    have := one_le_succ_pow s f
    nlinarith
  calc g (h s) ≤ C * (h s + 1) ^ e := hC _
    _ ≤ C * ((D + 1) * (s + 1) ^ f) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 e)
    _ = C * (D + 1) ^ e * (s + 1) ^ (f * e) := by rw [mul_pow, ← pow_mul]; ring

end PolyBounded

/-- A polynomial bound in the size is an FPT bound. -/
theorem FPTBound.of_poly {P : Parameterized} {t : P.I → ℕ} {g : ℕ → ℕ} (hg : PolyBounded g)
    (h : ∀ x, t x ≤ g (P.size x)) : FPTBound P t :=
  let ⟨C, e, hC⟩ := hg
  ⟨fun _ => C, e, fun x => (h x).trans (hC _)⟩

/-! ### Monotone majorants -/

/-- A monotone majorant of `f`. -/
def sup (f : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range (m + 1), f i

theorem le_sup (f : ℕ → ℕ) {i m : ℕ} (h : i ≤ m) : f i ≤ sup f m :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le h))

/-- The FPT bound of an oracle at a query whose parameter and size are bounded. -/
theorem query_bound (f : ℕ → ℕ) (e : ℕ) {κ σ m a s es : ℕ} (hκ : κ ≤ m)
    (hσ : σ ≤ a * (s + 1) ^ es) :
    f κ * (σ + 1) ^ e ≤ (sup f m * (a + 1) ^ e) * (s + 1) ^ (es * e) := by
  have h1 : σ + 1 ≤ (a + 1) * (s + 1) ^ es := by
    have := one_le_succ_pow s es
    nlinarith
  calc f κ * (σ + 1) ^ e ≤ sup f m * ((a + 1) * (s + 1) ^ es) ^ e :=
        Nat.mul_le_mul (le_sup f hκ) (Nat.pow_le_pow_left h1 e)
    _ = (sup f m * (a + 1) ^ e) * (s + 1) ^ (es * e) := by rw [mul_pow, ← pow_mul]; ring

/-! ### Change of parameter -/

/-- The same instances with another parameter. -/
def ParamProblem.withParam (P : ParamProblem) (κ : P.I → ℕ) : ParamProblem :=
  { P with param := κ }

/-- The same instances with another parameter. -/
def Parameterized.withParam (P : Parameterized) (κ : P.I → ℕ) : Parameterized :=
  { P with param := κ }

theorem FPTBound.withParam {P : Parameterized} {t : P.I → ℕ} {κ : P.I → ℕ} {g : ℕ → ℕ}
    (ht : FPTBound P t) (hκ : ∀ x, P.param x ≤ g (κ x)) : FPTBound (P.withParam κ) t := by
  obtain ⟨f, e, hf⟩ := ht
  exact ⟨fun m => sup f (g m), e, fun x =>
    (hf x).trans (Nat.mul_le_mul_right _ (le_sup f (hκ x)))⟩

/-- A computation that is FPT for one parameter is FPT for any parameter that bounds it. -/
theorem FPTComputable.withParam {M : CostModel} {P : Parameterized} {β : Type} {F : P.I → β}
    {κ : P.I → ℕ} {g : ℕ → ℕ} (hF : FPTComputable M P F) (hκ : ∀ x, P.param x ≤ g (κ x)) :
    FPTComputable M (P.withParam κ) F :=
  let ⟨t, ht, hb⟩ := hF
  ⟨t, ht, hb.withParam hκ⟩

/-- Fixed-parameter tractability for one parameter gives it for any parameter that bounds it. -/
theorem FPT.withParam {M : CostModel} {P : ParamProblem} {κ : P.I → ℕ} {g : ℕ → ℕ}
    (hP : FPT M P) (hκ : ∀ x, P.param x ≤ g (κ x)) : FPT M (P.withParam κ) :=
  let ⟨A, hA, hc⟩ := hP
  ⟨A, hA, FPTComputable.withParam (P := P.toParameterized) hc hκ⟩

/-! ### Reductions -/

/-- **An FPT many-one reduction.** -/
structure FPTReduction (M : CostModel) (P Q : ParamProblem) where
  /-- The reduction map. -/
  map : P.I → Q.I
  correct : ∀ x, P.Yes x ↔ Q.Yes (map x)
  computable : FPTComputable M P.toParameterized map
  /-- The parameter of the image is bounded by a function of the parameter. -/
  paramBound : ℕ → ℕ
  param_le : ∀ x, Q.param (map x) ≤ paramBound (P.param x)
  size_le : FPTBound P.toParameterized fun x => Q.size (map x)

/-- **An FPT truth-table reduction**: FPT-time many queries of bounded parameter and FPT-bounded
size, combined by a polynomial-time function of their answers. -/
structure TTReduction (M : CostModel) (P Q : ParamProblem) where
  /-- The queries. -/
  queries : P.I → List Q.I
  /-- The combining function. -/
  combine : List Bool → Bool
  correct : ∀ x, P.Yes x ↔ combine ((queries x).map Q.answer) = true
  computable : FPTComputable M P.toParameterized queries
  combine_runs : ∃ C e, M.Runs combine fun l => C * (l.length + 1) ^ e
  /-- The parameters of the queries are bounded by a function of the parameter. -/
  paramBound : ℕ → ℕ
  param_le : ∀ x, ∀ q ∈ queries x, Q.param q ≤ paramBound (P.param x)
  size_le : ∃ (f : ℕ → ℕ) (e : ℕ), ∀ x, ∀ q ∈ queries x,
    Q.size q ≤ f (P.param x) * (P.size x + 1) ^ e
  length_le : FPTBound P.toParameterized fun x => (queries x).length

variable {M : CostModel} {P Q : ParamProblem}

/-- **FPT is closed under FPT many-one reductions.** -/
theorem FPTReduction.fpt (R : FPTReduction M P Q) (hQ : FPT M Q) : FPT M P := by
  obtain ⟨A, hA, tA, hrun, f, e, hf⟩ := hQ
  obtain ⟨tm, hm, fm, em, hfm⟩ := R.computable
  obtain ⟨fs, es, hfs⟩ := R.size_le
  refine ⟨fun x => A (R.map x), fun x => (hA _).trans (R.correct x).symm,
    _, M.comp hm hrun,
    fun k => fm k + sup f (R.paramBound k) * (fs k + 1) ^ e, em + es * e, fun x => ?_⟩
  have h1 := hfm x
  have h2 := (hf (R.map x)).trans
    (query_bound f e (R.param_le x) (hfs x))
  have h3 := succ_pow_le (s := P.size x) (Nat.le_add_right em (es * e))
  have h4 := succ_pow_le (s := P.size x) (Nat.le_add_left (es * e) em)
  calc tm x + tA (R.map x)
      ≤ fm (P.param x) * (P.size x + 1) ^ (em + es * e) +
          sup f (R.paramBound (P.param x)) * (fs (P.param x) + 1) ^ e *
            (P.size x + 1) ^ (em + es * e) :=
        Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _ h3)) (h2.trans (Nat.mul_le_mul_left _ h4))
    _ = _ := by ring

/-- **FPT is closed under FPT truth-table reductions.** -/
theorem TTReduction.fpt (R : TTReduction M P Q) (hQ : FPT M Q) : FPT M P := by
  obtain ⟨A, hA, tA, hrun, f, e, hf⟩ := hQ
  obtain ⟨tq, hq, fq, eq, hfq⟩ := R.computable
  obtain ⟨C, ec, hc⟩ := R.combine_runs
  obtain ⟨fs, es, hfs⟩ := R.size_le
  obtain ⟨fl, el, hfl⟩ := R.length_le
  have hmapA : ∀ x, (R.queries x).map A = (R.queries x).map Q.answer := fun x =>
    List.map_congr_left fun q _ => ParamProblem.eq_answer hA q
  have hrun' := M.comp (M.comp hq (M.map hrun)) hc
  set B1 : ℕ → ℕ := fun k => sup f (R.paramBound k) * (fs k + 1) ^ e with hB1
  set E := eq + el + es * e + el * ec with hE
  refine ⟨fun x => R.combine ((R.queries x).map A), fun x => by beta_reduce; rw [hmapA, ← R.correct],
    _, hrun', fun k => fq k + fl k * B1 k + (fl k + 1) + C * (fl k + 1) ^ ec, E, fun x => ?_⟩
  set k := P.param x
  set s := P.size x
  have hS : ∀ {a}, a ≤ E → (s + 1) ^ a ≤ (s + 1) ^ E := fun h => succ_pow_le h
  have hlen := hfl x
  have b1 : tq x ≤ fq k * (s + 1) ^ E :=
    (hfq x).trans (Nat.mul_le_mul_left _ (hS (by omega)))
  have b2 : ((R.queries x).map tA).sum ≤ fl k * B1 k * (s + 1) ^ E := by
    have hq1 : ∀ y ∈ (R.queries x).map tA, y ≤ B1 k * (s + 1) ^ (es * e) := by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      exact (hf q).trans (query_bound f e (R.param_le x q hq) (hfs x q hq))
    have := List.sum_le_length_nsmul _ _ hq1
    rw [List.length_map, smul_eq_mul] at this
    calc ((R.queries x).map tA).sum ≤ (R.queries x).length * (B1 k * (s + 1) ^ (es * e)) := this
      _ ≤ (fl k * (s + 1) ^ el) * (B1 k * (s + 1) ^ (es * e)) := Nat.mul_le_mul_right _ hlen
      _ = fl k * B1 k * (s + 1) ^ (el + es * e) := by ring
      _ ≤ fl k * B1 k * (s + 1) ^ E := Nat.mul_le_mul_left _ (hS (by omega))
  have hlen1 : (R.queries x).length + 1 ≤ (fl k + 1) * (s + 1) ^ el := by
    have := one_le_succ_pow s el
    nlinarith
  have b3 : (R.queries x).length + 1 ≤ (fl k + 1) * (s + 1) ^ E :=
    hlen1.trans (Nat.mul_le_mul_left _ (hS (by omega)))
  have b4 : C * (((R.queries x).map A).length + 1) ^ ec ≤ C * (fl k + 1) ^ ec * (s + 1) ^ E := by
    rw [List.length_map]
    calc C * ((R.queries x).length + 1) ^ ec ≤ C * ((fl k + 1) * (s + 1) ^ el) ^ ec :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen1 ec)
      _ = C * (fl k + 1) ^ ec * (s + 1) ^ (el * ec) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ C * (fl k + 1) ^ ec * (s + 1) ^ E := Nat.mul_le_mul_left _ (hS (by omega))
  calc tq x + (((R.queries x).map tA).sum + (R.queries x).length + 1) +
        C * (((R.queries x).map A).length + 1) ^ ec
      ≤ fq k * (s + 1) ^ E + fl k * B1 k * (s + 1) ^ E + (fl k + 1) * (s + 1) ^ E +
          C * (fl k + 1) ^ ec * (s + 1) ^ E := by omega
    _ = _ := by ring

end Param

end HasseTreedepth
