import MathProofs.HasseTreedepth.Codes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-parameter tractability relative to a cost model

Mathlib has no parameterized complexity. This file sets up enough of it to state the corollary
of the paper and to prove its complexity-theoretic steps.

* `CostModel`: `Runs f t` says that `f` is computable within `t a` steps on input `a`, for
  functions between types with codes (`Codes.lean`). The closure laws of a model are fields of
  the structure, not axioms: larger time bounds; only output codes matter (`recode`); identity and
  constants; composition, pairing and projections; branching on a Boolean; mapping and filtering a
  list with an environment; disjunction of a list; the list `[0, …, n - 1]`; the length of a list,
  concatenation of the lists of a list, the entry at an index, and folding a list from the left
  with an environment and an accumulator; and arithmetic in time quadratic in the bit lengths.
  `TreeMachine.lean` defines a machine model and proves all of them for it.
* Derived laws: negation, conjunction, disjunction and conjunction of a list (`CostModel.all`),
  comparisons, divisibility (`CostModel.dvd`), plain `map`, and a fold in the sum of bounded step
  times (`PT.foldl`).
* `PolyIn`, `PT`, `SizePoly`: time polynomial in a size function, polynomial time, and results of
  polynomial size. `PTS` bundles the last two: functions of this kind compose without side
  conditions, and the closure lemmas build polynomial-time programs from the laws.
* `Parameterized`, `ParamProblem`: instances with a code, a size and a parameter, and a yes-set.
* `FPTBound`, `FPTComputable`, `FPT`: time `f (param x) * (size x + 1)^e`.
* `FPTReduction` (many-one) and `TTReduction` (truth-table, with polynomially many queries of
  bounded parameter and size, and a combining function of polynomial time), with the identity
  reduction `FPTReduction.refl` and composition `FPTReduction.trans`. FPT is closed under both
  (`FPTReduction.fpt`, `TTReduction.fpt`), and under a change of parameter that bounds the old
  parameter by a function of the new one (`FPT.withParam`).
* `PolyBounded`: bounded by a polynomial, with the closure lemmas used for size bounds.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-- The accumulators of a fold from the left, each paired with the element it receives: `acc`
with `a`, then the accumulators after each step. -/
def foldAccs {α β : Type} (f : β → α → β) : β → List α → List (β × α)
  | _, [] => []
  | acc, a :: l => (acc, a) :: foldAccs f (f acc a) l

theorem foldAccs_snd (f : β → α → β) (acc : β) (l : List α) :
    (foldAccs f acc l).map Prod.snd = l := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => simp only [foldAccs, List.map_cons, ih]

theorem foldAccs_length (f : β → α → β) (acc : β) (l : List α) :
    (foldAccs f acc l).length = l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => simp only [foldAccs, List.length_cons, ih]

/-- Every accumulator of the fold has the property `P` when the first one has it and every step
preserves it. -/
theorem foldAccs_induct {f : β → α → β} {P : β → Prop} {acc : β} {l : List α} (h0 : P acc)
    (hs : ∀ a ∈ l, ∀ acc, P acc → P (f acc a)) : ∀ p ∈ foldAccs f acc l, P p.1 := by
  induction l generalizing acc with
  | nil => intro p hp; cases hp
  | cons a l ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h0
    · exact ih (hs a List.mem_cons_self acc h0) (fun b hb acc hacc =>
        hs b (List.mem_cons_of_mem _ hb) acc hacc) p hp

/-- Mapping the elements of the accumulators of a fold. -/
theorem foldAccs_map_snd {γ : Type} (f : β → α → β) (acc : β) (l : List α) (u : α → γ) :
    (foldAccs f acc l).map (fun p => u p.2) = l.map u := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => simp only [foldAccs, List.map_cons, ih]

/-- The conjunction of a list is the negation of the disjunction of the negations. -/
theorem List.all_not_any (l : List Bool) : l.all id = !l.any (fun b => !b) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

/-- The disjunction of the values of a function on a list. -/
theorem List.any_map_id {α : Type} (f : α → Bool) (l : List α) : (l.map f).any id = l.any f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **A cost model.** `Runs f t` says that `f` is computable, on input `a`, within `t a` steps.
The fields after `Runs` are the closure laws that the proofs use. -/
structure CostModel where
  /-- `f` is computable within the time bound `t`. -/
  Runs : {α β : Type} → [Code α] → [Code β] → (α → β) → (α → ℕ) → Prop
  /-- A larger time bound. -/
  mono {α β : Type} [Code α] [Code β] {f : α → β} {t t' : α → ℕ} :
    Runs f t → (∀ a, t a ≤ t' a) → Runs f t'
  /-- Only codes matter: a function whose outputs have the same codes runs in the same time. -/
  recode {α β γ : Type} [Code α] [Code β] [Code γ] {f : α → β} {g : α → γ} {t : α → ℕ} :
    Runs f t → (∀ a, enc (g a) = enc (f a)) → Runs g t
  /-- The identity runs in constant time. -/
  ident {α : Type} [Code α] : ∃ c, Runs (fun a : α => a) fun _ => c
  /-- Constants run in constant time. -/
  const {α β : Type} [Code α] [Code β] (b : β) : ∃ c, Runs (fun _ : α => b) fun _ => c
  /-- Sequential composition. -/
  comp {α β γ : Type} [Code α] [Code β] [Code γ] {f : α → β} {g : β → γ} {t : α → ℕ}
    {s : β → ℕ} : Runs f t → Runs g s → Runs (fun a => g (f a)) fun a => t a + s (f a)
  /-- Pairing. -/
  pair {α β γ : Type} [Code α] [Code β] [Code γ] {f : α → β} {g : α → γ} {t s : α → ℕ} :
    Runs f t → Runs g s → Runs (fun a => (f a, g a)) fun a => t a + s a
  /-- The first projection runs in constant time. -/
  fst {α β : Type} [Code α] [Code β] : ∃ c, Runs (fun q : α × β => q.1) fun _ => c
  /-- The second projection runs in constant time. -/
  snd {α β : Type} [Code α] [Code β] : ∃ c, Runs (fun q : α × β => q.2) fun _ => c
  /-- Branching on a Boolean. -/
  branch {α β : Type} [Code α] [Code β] {c : α → Bool} {f g : α → β} {tc tf tg : α → ℕ} :
    Runs c tc → Runs f tf → Runs g tg →
      Runs (fun a => bif c a then f a else g a) fun a => tc a + tf a + tg a
  /-- Mapping over a list, with an environment. -/
  map {α β γ : Type} [Code α] [Code β] [Code γ] {f : γ × α → β} {t : γ × α → ℕ} :
    Runs f t → Runs (fun q : γ × List α => q.2.map fun a => f (q.1, a))
      fun q => (q.2.map fun a => t (q.1, a)).sum + q.2.length + 1
  /-- Filtering a list, with an environment. -/
  filter {α γ : Type} [Code α] [Code γ] {p : γ × α → Bool} {t : γ × α → ℕ} :
    Runs p t → Runs (fun q : γ × List α => q.2.filter fun a => p (q.1, a))
      fun q => (q.2.map fun a => t (q.1, a)).sum + q.2.length + 1
  /-- Disjunction of a list runs in linear time. -/
  any : ∃ c, Runs (fun l : List Bool => l.any id) fun l => c * (l.length + 1)
  /-- The list `[0, 1, …, n - 1]` in time polynomial in `n`. -/
  range : ∃ c e, Runs List.range fun n => c * (n + 1) ^ e
  /-- The length of a list in time polynomial in it. -/
  length {α : Type} [Code α] :
    ∃ c e, Runs (fun l : List α => l.length) fun l => c * (l.length + 1) ^ e
  /-- Concatenating the lists of a list in linear time. -/
  flatten {α : Type} [Code α] :
    ∃ c, Runs (fun l : List (List α) => l.flatten)
      fun l => c * ((l.map List.length).sum + l.length + 1)
  /-- The entry of a list at an index, or a default, in time polynomial in the index. -/
  getD {α : Type} [Code α] (d : α) :
    ∃ c e, Runs (fun q : List α × ℕ => q.1.getD q.2 d) fun q => c * (q.2 + 1) ^ e
  /-- Folding a list from the left, with an environment and an accumulator. The time is the sum,
  over the elements, of the time of the step on the accumulator it receives, and the length. -/
  foldl {α β γ : Type} [Code α] [Code β] [Code γ] {f : γ × β × α → β} {t : γ × β × α → ℕ} :
    Runs f t →
    Runs (fun q : γ × β × List α => q.2.2.foldl (fun acc a => f (q.1, acc, a)) q.2.1)
      fun q => ((foldAccs (fun acc a => f (q.1, acc, a)) q.2.1 q.2.2).map
        fun p => t (q.1, p.1, p.2)).sum + q.2.2.length + 1
  /-- Arithmetic in time quadratic in the bit lengths. -/
  arith (o : Op) : Runs (fun q : ℕ × ℕ => o.eval q.1 q.2) fun q => Op.cost q.1 q.2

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

/-- A sum of affine terms. -/
theorem sum_map_affine {α : Type} (l : List α) (u : α → ℕ) (c d : ℕ) :
    (l.map fun a => c * u a + d).sum = c * (l.map u).sum + d * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-! ### Polynomial time relative to a size -/

/-- `t` is bounded by a polynomial in the size `σ`. -/
def PolyIn {α : Type} (t σ : α → ℕ) : Prop := ∃ C e, ∀ a, t a ≤ C * (σ a + 1) ^ e

namespace PolyIn

variable {α β : Type} {t u σ : α → ℕ}

theorem const (c : ℕ) : PolyIn (fun _ : α => c) σ := ⟨c, 0, fun _ => by simp⟩

theorem self : PolyIn σ σ := ⟨1, 1, fun _ => by simp⟩

theorem mono (h : PolyIn t σ) (h' : ∀ a, u a ≤ t a) : PolyIn u σ :=
  let ⟨C, e, hC⟩ := h
  ⟨C, e, fun a => (h' a).trans (hC a)⟩

theorem of_poly {g : ℕ → ℕ} (hg : PolyBounded g) (h : ∀ a, t a ≤ g (σ a)) : PolyIn t σ :=
  let ⟨C, e, hC⟩ := hg
  ⟨C, e, fun a => (h a).trans (hC _)⟩

theorem add (ht : PolyIn t σ) (hu : PolyIn u σ) : PolyIn (fun a => t a + u a) σ := by
  obtain ⟨C, e, hC⟩ := ht
  obtain ⟨D, f, hD⟩ := hu
  refine ⟨C + D, e + f, fun a => ?_⟩
  have h1 := succ_pow_le (s := σ a) (Nat.le_add_right e f)
  have h2 := succ_pow_le (s := σ a) (Nat.le_add_left f e)
  calc t a + u a ≤ C * (σ a + 1) ^ e + D * (σ a + 1) ^ f := Nat.add_le_add (hC a) (hD a)
    _ ≤ C * (σ a + 1) ^ (e + f) + D * (σ a + 1) ^ (e + f) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (C + D) * (σ a + 1) ^ (e + f) := by ring

theorem mul (ht : PolyIn t σ) (hu : PolyIn u σ) : PolyIn (fun a => t a * u a) σ := by
  obtain ⟨C, e, hC⟩ := ht
  obtain ⟨D, f, hD⟩ := hu
  refine ⟨C * D, e + f, fun a => ?_⟩
  calc t a * u a ≤ (C * (σ a + 1) ^ e) * (D * (σ a + 1) ^ f) := Nat.mul_le_mul (hC a) (hD a)
    _ = C * D * (σ a + 1) ^ (e + f) := by ring

/-- Composition: a polynomial in a size that is itself polynomial. -/
theorem comp {τ : β → ℕ} {s : β → ℕ} {f : α → β} (hs : PolyIn s τ)
    (hf : PolyIn (fun a => τ (f a)) σ) : PolyIn (fun a => s (f a)) σ := by
  obtain ⟨C, e, hC⟩ := hs
  obtain ⟨D, d, hD⟩ := hf
  refine ⟨C * (D + 1) ^ e, d * e, fun a => ?_⟩
  have h1 : τ (f a) + 1 ≤ (D + 1) * (σ a + 1) ^ d := by
    have := hD a
    have := one_le_succ_pow (σ a) d
    nlinarith
  calc s (f a) ≤ C * (τ (f a) + 1) ^ e := hC _
    _ ≤ C * ((D + 1) * (σ a + 1) ^ d) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 e)
    _ = C * (D + 1) ^ e * (σ a + 1) ^ (d * e) := by rw [mul_pow, ← pow_mul]; ring

end PolyIn

/-! ### Derived laws -/

namespace CostModel

variable (M : CostModel)

/-- Equal functions run in the same time. -/
theorem of_eq {α β : Type} [Code α] [Code β] {f g : α → β} {t : α → ℕ} (h : M.Runs f t)
    (hfg : ∀ a, g a = f a) : M.Runs g t :=
  M.recode h fun a => by rw [hfg]

theorem not : ∃ c, M.Runs (fun b : Bool => !b) fun _ => c := by
  obtain ⟨c1, h1⟩ := M.ident (α := Bool)
  obtain ⟨c2, h2⟩ := M.const (α := Bool) false
  obtain ⟨c3, h3⟩ := M.const (α := Bool) true
  exact ⟨c1 + c2 + c3, M.of_eq (M.branch h1 h2 h3) fun b => by cases b <;> rfl⟩

/-- Conjunction of the results of two computations. -/
theorem and {α : Type} [Code α] {p q : α → Bool} {tp tq : α → ℕ} (hp : M.Runs p tp)
    (hq : M.Runs q tq) : ∃ c, M.Runs (fun a => p a && q a) fun a => tp a + tq a + c := by
  obtain ⟨c, hc⟩ := M.const (α := α) false
  exact ⟨c, M.of_eq (M.branch hp hq hc) fun a => by cases p a <;> rfl⟩

/-- Disjunction of the results of two computations. -/
theorem or {α : Type} [Code α] {p q : α → Bool} {tp tq : α → ℕ} (hp : M.Runs p tp)
    (hq : M.Runs q tq) : ∃ c, M.Runs (fun a => p a || q a) fun a => tp a + c + tq a := by
  obtain ⟨c, hc⟩ := M.const (α := α) true
  exact ⟨c, M.of_eq (M.branch hp hc hq) fun a => by cases p a <;> rfl⟩

theorem toNat_decide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

/-- Comparison `a < b`. -/
theorem lt : M.Runs (fun q : ℕ × ℕ => decide (q.1 < q.2)) fun q => Op.cost q.1 q.2 :=
  M.recode (M.arith Op.lt) fun q => by simp [Op.eval, toNat_decide]

/-- Comparison `a ≤ b`. -/
theorem le : M.Runs (fun q : ℕ × ℕ => decide (q.1 ≤ q.2)) fun q => Op.cost q.1 q.2 :=
  M.recode (M.arith Op.le) fun q => by simp [Op.eval, toNat_decide]

/-- Equality `a = b`. -/
theorem beq : M.Runs (fun q : ℕ × ℕ => decide (q.1 = q.2)) fun q => Op.cost q.1 q.2 :=
  M.recode (M.arith Op.eq) fun q => by simp [Op.eval, toNat_decide]

/-- **Divisibility** in time quadratic in the bit lengths: `b ∣ a` iff `a % b = 0`. -/
theorem dvd : ∃ c, M.Runs (fun q : ℕ × ℕ => decide (q.2 ∣ q.1))
    fun q => c * (q.1.size + q.2.size + 1) ^ 2 := by
  obtain ⟨c0, h0⟩ := M.const (α := ℕ × ℕ) 0
  have h := M.comp (M.pair (M.arith Op.mod) h0) M.beq
  refine ⟨2 + c0, M.mono (M.recode h fun q => ?_) fun q => ?_⟩
  · simp only [Op.eval, enc_bool, Nat.dvd_iff_mod_eq_zero]
    by_cases hq : q.1 % q.2 = 0 <;> simp [hq]
  · simp only [Op.eval, Op.cost]
    have hm : (q.1 % q.2).size ≤ q.1.size := Nat.size_le_size (Nat.mod_le _ _)
    have h1 : 1 ≤ (q.1.size + q.2.size + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : ((q.1 % q.2).size + (0 : ℕ).size + 1) ^ 2 ≤ (q.1.size + q.2.size + 1) ^ 2 :=
      Nat.pow_le_pow_left (by simp; omega) 2
    nlinarith

/-- Mapping over a list without an environment. -/
theorem mapList {α β : Type} [Code α] [Code β] {f : α → β} {t : α → ℕ} (h : M.Runs f t) :
    ∃ c, M.Runs (List.map f) fun l => c * ((l.map t).sum + l.length + 1) := by
  obtain ⟨c1, h1⟩ := M.snd (α := Unit) (β := α)
  obtain ⟨c2, h2⟩ := M.const (α := List α) ()
  obtain ⟨c3, h3⟩ := M.ident (α := List α)
  have hm := M.map (M.comp h1 h)
  have hc := M.comp (M.pair h2 h3) hm
  refine ⟨c1 + c2 + c3 + 2, M.mono (M.of_eq hc fun l => rfl) fun l => ?_⟩
  have hs : (l.map fun a => c1 + t a).sum = c1 * l.length + (l.map t).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  show c2 + c3 + ((l.map fun a => c1 + t a).sum + l.length + 1) ≤ _
  rw [hs]
  nlinarith [Nat.zero_le c1, Nat.zero_le (l.map t).sum]

/-- Conjunction of a list of Booleans, in linear time: the negation of the disjunction of the
negations. -/
theorem all : ∃ c, M.Runs (fun l : List Bool => l.all id) fun l => c * (l.length + 1) := by
  obtain ⟨c1, h1⟩ := M.not
  obtain ⟨cm, hm⟩ := M.mapList h1
  obtain ⟨c2, h2⟩ := M.any
  obtain ⟨c3, h3⟩ := M.not
  have h := M.comp (M.comp hm h2) h3
  refine ⟨cm * (c1 + 1) + c2 + c3, M.mono (M.recode h fun l => ?_) fun l => ?_⟩
  · rw [List.all_not_any, List.any_map_id]
  · have hlen : (l.map fun b => !b).length = l.length := List.length_map _
    show cm * ((l.map fun _ => c1).sum + l.length + 1) + c2 * ((l.map fun b => !b).length + 1) + c3 ≤
      _
    rw [show (l.map fun _ => c1).sum = c1 * l.length by simp [mul_comm], hlen]
    have h1 : 1 ≤ l.length + 1 := Nat.succ_pos _
    nlinarith [Nat.zero_le cm, Nat.zero_le c1, Nat.zero_le c2, Nat.zero_le c3]

end CostModel

/-! ### Polynomial-time functions -/

/-- `f` runs in time polynomial in the size of the code of its argument. -/
def PT (M : CostModel) {α β : Type} [Code α] [Code β] (f : α → β) : Prop :=
  ∃ t, M.Runs f t ∧ PolyIn t csize

/-- The size of the code of `f a` is polynomial in the size of the code of `a`. -/
def SizePoly {α β : Type} [Code α] [Code β] (f : α → β) : Prop :=
  PolyIn (fun a => csize (f a)) csize

theorem sum_map_le_of_mem {γ : Type} {l : List γ} {v : γ → ℕ} {B : ℕ} (h : ∀ a ∈ l, v a ≤ B) :
    (l.map v).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

section ListBounds

variable {α γ : Type} [Code α] [Code γ]

theorem csize_env_le {q : γ × List α} {a : α} (ha : a ∈ q.2) : csize (q.1, a) ≤ csize q := by
  have := csize_le_of_mem ha
  rw [csize_prod, show csize q = csize q.1 + csize q.2 + 1 from rfl]
  omega

theorem length_le_csize_env (q : γ × List α) : q.2.length ≤ csize q :=
  (length_le_csize q.2).trans (csize_snd_le q)

/-- A sum over the elements of the list of `q`, of terms polynomial in their size with the
environment, is polynomial in the size of `q`. -/
theorem polyIn_sum_env {v : γ × α → ℕ} (hv : PolyIn v csize) :
    PolyIn (fun q : γ × List α => (q.2.map fun a => v (q.1, a)).sum + q.2.length + 1) csize := by
  obtain ⟨C, e, hC⟩ := hv
  refine ⟨C + 2, e + 1, fun q => ?_⟩
  set s := csize q
  have hmem : ∀ a ∈ q.2, v (q.1, a) ≤ C * (s + 1) ^ e := fun a ha =>
    (hC _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have := csize_env_le ha; omega) e))
  have hsum := sum_map_le_of_mem hmem
  have hlen : q.2.length ≤ s := length_le_csize_env q
  have h1 : 1 ≤ (s + 1) ^ e := one_le_succ_pow s e
  have h2 : q.2.length * (C * (s + 1) ^ e) ≤ C * (s + 1) ^ (e + 1) := by
    rw [pow_succ]
    calc q.2.length * (C * (s + 1) ^ e) ≤ (s + 1) * (C * (s + 1) ^ e) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = C * ((s + 1) ^ e * (s + 1)) := by ring
  have h3 : s + 1 ≤ (s + 1) ^ (e + 1) := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_left _ h1
  nlinarith

end ListBounds

namespace SizePoly

variable {α β γ δ : Type} [Code α] [Code β] [Code γ] [Code δ]

theorem ident : SizePoly fun a : α => a := PolyIn.self

theorem const (b : β) : SizePoly fun _ : α => b := PolyIn.const _

theorem fst : SizePoly fun q : α × β => q.1 := PolyIn.self.mono csize_fst_le

theorem snd : SizePoly fun q : α × β => q.2 := PolyIn.self.mono csize_snd_le

theorem of_le {f : α → β} {g : α → γ} (hf : SizePoly f) (h : ∀ a, csize (g a) ≤ csize (f a)) :
    SizePoly g :=
  hf.mono h

theorem comp {f : α → β} {g : β → γ} (hf : SizePoly f) (hg : SizePoly g) :
    SizePoly fun a => g (f a) :=
  PolyIn.comp (s := fun b => csize (g b)) (τ := csize) (f := f) hg hf

theorem pair {f : α → β} {g : α → γ} (hf : SizePoly f) (hg : SizePoly g) :
    SizePoly fun a => (f a, g a) :=
  ((hf.add hg).add (PolyIn.const 1)).mono fun _ => le_rfl

theorem branch {c : α → Bool} {f g : α → β} (hf : SizePoly f) (hg : SizePoly g) :
    SizePoly fun a => bif c a then f a else g a :=
  (PolyIn.add hf hg).mono fun a => by
    show csize (bif c a then f a else g a) ≤ csize (f a) + csize (g a)
    cases c a <;> simp

theorem ite {c : α → Prop} [DecidablePred c] {f g : α → β} (hf : SizePoly f)
    (hg : SizePoly g) : SizePoly fun a => if c a then f a else g a :=
  (PolyIn.add hf hg).mono fun a => by
    show csize (if c a then f a else g a) ≤ csize (f a) + csize (g a)
    split_ifs <;> omega

theorem arith (o : Op) : SizePoly fun q : ℕ × ℕ => o.eval q.1 q.2 :=
  ⟨2, 2, fun q => by
    have h := o.eval_le q.1 q.2
    have hq : q.1 + q.2 + 1 ≤ csize q + 1 := by
      rw [show csize q = csize q.1 + csize q.2 + 1 from rfl, csize_nat, csize_nat]; omega
    have := Nat.pow_le_pow_left hq 2
    show csize (o.eval q.1 q.2) ≤ 2 * (csize q + 1) ^ 2
    rw [csize_nat]
    have : 1 ≤ (csize q + 1) ^ 2 := one_le_succ_pow _ 2
    omega⟩

theorem bool (f : α → Bool) : SizePoly f :=
  (PolyIn.const 2).mono fun a => csize_bool_le (f a)

theorem map {f : γ × α → β} (hf : SizePoly f) :
    SizePoly fun q : γ × List α => q.2.map fun a => f (q.1, a) :=
  (polyIn_sum_env hf).mono fun q => by
    rw [csize_list, List.map_map, List.length_map]
    exact le_rfl

theorem filter (p : γ × α → Bool) :
    SizePoly fun q : γ × List α => q.2.filter fun a => p (q.1, a) :=
  PolyIn.self.mono fun q => by
    have h : ∀ l : List α, csize (l.filter fun a => p (q.1, a)) ≤ csize l := by
      intro l
      induction l with
      | nil => exact le_rfl
      | cons a l ih =>
        rw [List.filter_cons]
        split_ifs
        · rw [csize_cons, csize_cons]; omega
        · rw [csize_cons]; omega
    exact (h q.2).trans (csize_snd_le q)

theorem range : SizePoly List.range :=
  ⟨1, 2, fun n => by
    have hmem : ∀ i ∈ List.range n, csize i ≤ n := fun i hi => by
      rw [csize_nat]; exact List.mem_range.1 hi
    have h := sum_map_le_of_mem hmem
    rw [List.length_range] at h
    show csize (List.range n) ≤ 1 * (csize n + 1) ^ 2
    rw [csize_list, List.length_range, csize_nat]
    have : n * n ≤ (n + 1 + 1) ^ 2 := by nlinarith
    nlinarith⟩

theorem length : SizePoly fun l : List α => l.length :=
  PolyIn.self.mono fun l => by
    show csize l.length ≤ csize l
    rw [csize_nat, csize_list]
    omega

theorem flatten : SizePoly fun l : List (List α) => l.flatten := PolyIn.self.mono csize_flatten_le

theorem getD (d : α) : SizePoly fun q : List α × ℕ => q.1.getD q.2 d :=
  (PolyIn.self.add (PolyIn.const (csize d))).mono fun q =>
    (csize_getD_le q.1 q.2 d).trans (Nat.add_le_add_right (csize_fst_le q) _)

end SizePoly

namespace PT

variable {M : CostModel} {α β γ δ : Type} [Code α] [Code β] [Code γ] [Code δ]

theorem of_runs {f : α → β} {t : α → ℕ} (h : M.Runs f t) (ht : PolyIn t csize) : PT M f :=
  ⟨t, h, ht⟩

theorem of_const_runs {f : α → β} {c : ℕ} (h : M.Runs f fun _ => c) : PT M f :=
  ⟨_, h, PolyIn.const c⟩

theorem ident : PT M fun a : α => a :=
  let ⟨_, h⟩ := M.ident (α := α)
  of_const_runs h

theorem const (b : β) : PT M fun _ : α => b :=
  let ⟨_, h⟩ := M.const (α := α) b
  of_const_runs h

theorem fst : PT M fun q : α × β => q.1 :=
  let ⟨_, h⟩ := M.fst (α := α) (β := β)
  of_const_runs h

theorem snd : PT M fun q : α × β => q.2 :=
  let ⟨_, h⟩ := M.snd (α := α) (β := β)
  of_const_runs h

theorem of_eq {f g : α → β} (h : PT M f) (hfg : ∀ a, g a = f a) : PT M g :=
  let ⟨t, ht, hp⟩ := h
  ⟨t, M.of_eq ht hfg, hp⟩

theorem recode {f : α → β} {g : α → γ} (h : PT M f) (hfg : ∀ a, enc (g a) = enc (f a)) :
    PT M g :=
  let ⟨t, ht, hp⟩ := h
  ⟨t, M.recode ht hfg, hp⟩

theorem comp {f : α → β} {g : β → γ} (hf : PT M f) (hg : PT M g) (hs : SizePoly f) :
    PT M fun a => g (f a) := by
  obtain ⟨t, ht, hpt⟩ := hf
  obtain ⟨s, hs', hps⟩ := hg
  exact ⟨_, M.comp ht hs', hpt.add (hps.comp hs)⟩

theorem pair {f : α → β} {g : α → γ} (hf : PT M f) (hg : PT M g) :
    PT M fun a => (f a, g a) := by
  obtain ⟨t, ht, hpt⟩ := hf
  obtain ⟨s, hs, hps⟩ := hg
  exact ⟨_, M.pair ht hs, hpt.add hps⟩

theorem branch {c : α → Bool} {f g : α → β} (hc : PT M c) (hf : PT M f) (hg : PT M g) :
    PT M fun a => bif c a then f a else g a := by
  obtain ⟨tc, htc, hpc⟩ := hc
  obtain ⟨tf, htf, hpf⟩ := hf
  obtain ⟨tg, htg, hpg⟩ := hg
  exact ⟨_, M.branch htc htf htg, (hpc.add hpf).add hpg⟩

theorem ite {c : α → Prop} [DecidablePred c] {f g : α → β} (hc : PT M fun a => decide (c a))
    (hf : PT M f) (hg : PT M g) : PT M fun a => if c a then f a else g a :=
  (branch hc hf hg).of_eq fun a => by by_cases h : c a <;> simp [h]

theorem and {p q : α → Bool} (hp : PT M p) (hq : PT M q) : PT M fun a => p a && q a :=
  (branch hp hq (const false)).of_eq fun a => by cases p a <;> rfl

theorem or {p q : α → Bool} (hp : PT M p) (hq : PT M q) : PT M fun a => p a || q a :=
  (branch hp (const true) hq).of_eq fun a => by cases p a <;> rfl

theorem not {p : α → Bool} (hp : PT M p) : PT M fun a => !p a :=
  (branch hp (const false) (const true)).of_eq fun a => by cases p a <;> rfl

/-- Arithmetic. -/
theorem arith (o : Op) : PT M fun q : ℕ × ℕ => o.eval q.1 q.2 :=
  ⟨_, M.arith o, ⟨1, 2, fun q => by
    show Op.cost q.1 q.2 ≤ 1 * (csize q + 1) ^ 2
    have h := Op.cost_le q.1 q.2
    have hq : q.1 + q.2 + 1 ≤ csize q + 1 := by
      rw [show csize q = csize q.1 + csize q.2 + 1 from rfl, csize_nat, csize_nat]; omega
    have := Nat.pow_le_pow_left hq 2
    omega⟩⟩

/-- Arithmetic on two computed values of polynomial size. -/
theorem arith₂ (o : Op) {f g : α → ℕ} (hf : PT M f) (hg : PT M g) (hfs : SizePoly f)
    (hgs : SizePoly g) : PT M fun a => o.eval (f a) (g a) :=
  comp (pair hf hg) (arith o) (hfs.pair hgs)

theorem lt {f g : α → ℕ} (hf : PT M f) (hg : PT M g) (hfs : SizePoly f) (hgs : SizePoly g) :
    PT M fun a => decide (f a < g a) :=
  (arith₂ Op.lt hf hg hfs hgs).recode fun a => by simp [Op.eval, CostModel.toNat_decide]

theorem le {f g : α → ℕ} (hf : PT M f) (hg : PT M g) (hfs : SizePoly f) (hgs : SizePoly g) :
    PT M fun a => decide (f a ≤ g a) :=
  (arith₂ Op.le hf hg hfs hgs).recode fun a => by simp [Op.eval, CostModel.toNat_decide]

theorem beq {f g : α → ℕ} (hf : PT M f) (hg : PT M g) (hfs : SizePoly f) (hgs : SizePoly g) :
    PT M fun a => decide (f a = g a) :=
  (arith₂ Op.eq hf hg hfs hgs).recode fun a => by simp [Op.eval, CostModel.toNat_decide]

/-- Mapping a polynomial-time function over a list, with an environment. -/
theorem map {f : γ × α → β} (hf : PT M f) :
    PT M fun q : γ × List α => q.2.map fun a => f (q.1, a) := by
  obtain ⟨t, ht, hpt⟩ := hf
  exact ⟨_, M.map ht, polyIn_sum_env hpt⟩

/-- Filtering a list by a polynomial-time test, with an environment. -/
theorem filter {p : γ × α → Bool} (hp : PT M p) :
    PT M fun q : γ × List α => q.2.filter fun a => p (q.1, a) := by
  obtain ⟨t, ht, hpt⟩ := hp
  exact ⟨_, M.filter ht, polyIn_sum_env hpt⟩

theorem range : PT M List.range := by
  obtain ⟨c, e, h⟩ := M.range
  refine ⟨_, h, c, e, fun n => ?_⟩
  show c * (n + 1) ^ e ≤ c * (csize n + 1) ^ e
  rw [csize_nat]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)

theorem any : PT M fun l : List Bool => l.any id :=
  let ⟨c, h⟩ := M.any
  ⟨_, h, ((PolyIn.const c).mul (PolyIn.self.add (PolyIn.const 1))).mono fun l =>
    Nat.mul_le_mul_left _ (by have := length_le_csize l; omega)⟩

theorem length : PT M fun l : List α => l.length := by
  obtain ⟨c, e, h⟩ := M.length (α := α)
  exact ⟨_, h, c, e, fun l => Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by have := length_le_csize l; omega) e)⟩

theorem flatten : PT M fun l : List (List α) => l.flatten := by
  obtain ⟨c, h⟩ := M.flatten (α := α)
  exact ⟨_, h, c, 1, fun l => by
    have := sum_length_add_length_lt_csize l
    rw [pow_one]
    exact Nat.mul_le_mul_left _ (by omega)⟩

theorem getD (d : α) : PT M fun q : List α × ℕ => q.1.getD q.2 d := by
  obtain ⟨c, e, h⟩ := M.getD d
  exact ⟨_, h, c, e, fun q => Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by have := csize_snd_le q; rw [csize_nat] at this; omega) e)⟩

/-- Conjunction of a list of Booleans. -/
theorem all : PT M fun l : List Bool => l.all id := by
  obtain ⟨c, h⟩ := M.all
  exact ⟨_, h, c, 1, fun l => Nat.mul_le_mul_left _ (by
    have := length_le_csize l; simp only [pow_one]; omega)⟩

/-- The length of the list of a pair is below the size of the pair. -/
theorem polyIn_length_snd {α γ : Type} [Code α] [Code γ] :
    PolyIn (fun q : γ × List α => q.2.length) csize :=
  PolyIn.self.mono fun q => (length_le_csize q.2).trans (csize_snd_le q)

/-- Folding a list from the left, with an environment. The step runs in time `t (γ, acc, a)`,
bounded by `B (γ, l)` on the accumulators `acc` that have the property `P (γ, l) acc`, for the
elements `a` of the list `l`; the first accumulator has `P (γ, l)` and the steps preserve it. -/
theorem foldl {α β γ : Type} [Code α] [Code β] [Code γ] {f : γ × β × α → β} {t : γ × β × α → ℕ}
    {P : γ × List α → β → Prop} {B : γ × List α → ℕ} (init : β) (h : M.Runs f t)
    (hP : ∀ q : γ × List α, P q init ∧ ∀ a ∈ q.2, ∀ acc, P q acc → P q (f (q.1, acc, a)))
    (hb : ∀ q : γ × List α, ∀ a ∈ q.2, ∀ acc, P q acc → t (q.1, acc, a) ≤ B q)
    (hB : PolyIn B csize) :
    PT M fun q : γ × List α => q.2.foldl (fun acc a => f (q.1, acc, a)) init := by
  obtain ⟨c1, hc1⟩ := M.const (α := γ × List α) init
  obtain ⟨c0, hid⟩ := M.fst (α := γ) (β := List α)
  obtain ⟨c2, hid2⟩ := M.snd (α := γ) (β := List α)
  have hshape := M.pair hid (M.pair hc1 hid2)
  have hfold := M.foldl h
  set d : ℕ := c0 + c1 + c2 + 1 with hd
  have hrun : M.Runs (fun q : γ × List α => q.2.foldl (fun acc a => f (q.1, acc, a)) init)
      (fun q => q.2.length * (B q + d) + q.2.length + 1 + d) := by
    refine M.mono (M.comp hshape hfold) fun q => ?_
    have hmem : ∀ p ∈ foldAccs (fun acc a => f (q.1, acc, a)) init q.2, p.2 ∈ q.2 := by
      intro p hp
      have h := List.mem_map_of_mem (f := Prod.snd) hp
      rwa [foldAccs_snd] at h
    have hsum : ((foldAccs (fun acc a => f (q.1, acc, a)) init q.2).map
        fun p => t (q.1, p.1, p.2)).sum ≤
        ((foldAccs (fun acc a => f (q.1, acc, a)) init q.2).map fun p => B q).sum :=
      List.sum_le_sum fun p hp => hb q p.2 (hmem p hp) p.1
        (foldAccs_induct (hP q).1 (hP q).2 p hp)
    have heq : (foldAccs (fun acc a => f (q.1, acc, a)) init q.2).map (fun p => B q) =
        q.2.map fun _ => B q := foldAccs_map_snd _ _ _ (fun _ => B q)
    rw [heq] at hsum
    have hsplit : (q.2.map fun _ => B q).sum = q.2.length * B q := by
      induction q.2 with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    rw [hsplit] at hsum
    dsimp only
    rw [mul_add]
    omega
  refine ⟨_, hrun, (((polyIn_length_snd.mul (hB.add (PolyIn.const d))).add polyIn_length_snd).add
    (PolyIn.const 1)).add (PolyIn.const d)⟩

end PT

/-! ### Polynomial time with results of polynomial size -/

/-- `f` runs in polynomial time and its results have polynomial size: the functions that compose
without side conditions. -/
def PTS (M : CostModel) {α β : Type} [Code α] [Code β] (f : α → β) : Prop :=
  PT M f ∧ SizePoly f

namespace PTS

variable {M : CostModel} {α β γ δ : Type} [Code α] [Code β] [Code γ] [Code δ]

theorem ident : PTS M fun a : α => a := ⟨PT.ident, SizePoly.ident⟩

theorem const (b : β) : PTS M fun _ : α => b := ⟨PT.const b, SizePoly.const b⟩

theorem fst : PTS M fun q : α × β => q.1 := ⟨PT.fst, SizePoly.fst⟩

theorem snd : PTS M fun q : α × β => q.2 := ⟨PT.snd, SizePoly.snd⟩

theorem of_eq {f g : α → β} (h : PTS M f) (hfg : ∀ a, g a = f a) : PTS M g :=
  ⟨h.1.of_eq hfg, h.2.mono fun a => by rw [hfg]⟩

theorem recode {f : α → β} {g : α → γ} (h : PTS M f) (hfg : ∀ a, enc (g a) = enc (f a)) :
    PTS M g :=
  ⟨h.1.recode hfg, h.2.mono fun a => by
    show (enc (g a)).size ≤ (enc (f a)).size
    rw [hfg]⟩

theorem comp {f : α → β} {g : β → γ} (hf : PTS M f) (hg : PTS M g) : PTS M fun a => g (f a) :=
  ⟨hf.1.comp hg.1 hf.2, hf.2.comp hg.2⟩

theorem pair {f : α → β} {g : α → γ} (hf : PTS M f) (hg : PTS M g) :
    PTS M fun a => (f a, g a) :=
  ⟨hf.1.pair hg.1, hf.2.pair hg.2⟩

theorem branch {c : α → Bool} {f g : α → β} (hc : PT M c) (hf : PTS M f) (hg : PTS M g) :
    PTS M fun a => bif c a then f a else g a :=
  ⟨PT.branch hc hf.1 hg.1, SizePoly.branch hf.2 hg.2⟩

theorem ite {c : α → Prop} [DecidablePred c] {f g : α → β} (hc : PT M fun a => decide (c a))
    (hf : PTS M f) (hg : PTS M g) : PTS M fun a => if c a then f a else g a :=
  ⟨PT.ite hc hf.1 hg.1, SizePoly.ite hf.2 hg.2⟩

theorem of_bool {f : α → Bool} (h : PT M f) : PTS M f := ⟨h, SizePoly.bool f⟩

theorem arith (o : Op) : PTS M fun q : ℕ × ℕ => o.eval q.1 q.2 := ⟨PT.arith o, SizePoly.arith o⟩

theorem arith₂ (o : Op) {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) :
    PTS M fun a => o.eval (f a) (g a) :=
  (hf.pair hg).comp (arith o)

theorem add {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PTS M fun a => f a + g a :=
  (arith₂ Op.add hf hg).of_eq fun _ => rfl

theorem mul {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PTS M fun a => f a * g a :=
  (arith₂ Op.mul hf hg).of_eq fun _ => rfl

theorem pow {f : α → ℕ} (hf : PTS M f) (n : ℕ) : PTS M fun a => f a ^ n := by
  induction n with
  | zero => exact (const 1).of_eq fun _ => pow_zero _
  | succ n ih => exact (ih.mul hf).of_eq fun _ => pow_succ _ _

theorem lt {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PT M fun a => decide (f a < g a) :=
  PT.lt hf.1 hg.1 hf.2 hg.2

theorem le {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PT M fun a => decide (f a ≤ g a) :=
  PT.le hf.1 hg.1 hf.2 hg.2

theorem beq {f g : α → ℕ} (hf : PTS M f) (hg : PTS M g) : PT M fun a => decide (f a = g a) :=
  PT.beq hf.1 hg.1 hf.2 hg.2

theorem map {f : γ × α → β} (hf : PTS M f) :
    PTS M fun q : γ × List α => q.2.map fun a => f (q.1, a) :=
  ⟨PT.map hf.1, SizePoly.map hf.2⟩

theorem filter {p : γ × α → Bool} (hp : PT M p) :
    PTS M fun q : γ × List α => q.2.filter fun a => p (q.1, a) :=
  ⟨PT.filter hp, SizePoly.filter p⟩

theorem range : PTS M List.range := ⟨PT.range, SizePoly.range⟩

theorem any : PTS M fun l : List Bool => l.any id := of_bool PT.any

theorem length : PTS M fun l : List α => l.length := ⟨PT.length, SizePoly.length⟩

theorem flatten : PTS M fun l : List (List α) => l.flatten := ⟨PT.flatten, SizePoly.flatten⟩

theorem getD (d : α) : PTS M fun q : List α × ℕ => q.1.getD q.2 d := ⟨PT.getD d, SizePoly.getD d⟩

theorem all : PTS M fun l : List Bool => l.all id := of_bool PT.all

/-! #### Derived list operations -/

/-- Mapping without an environment. -/
theorem map' {f : α → β} (hf : PTS M f) : PTS M (List.map f) :=
  (((const ()).pair ident).comp (map (snd.comp hf))).of_eq fun _ => rfl

/-- Concatenation of two lists: the pair `(l, l')` has the code of the list `[l, l']`. -/
theorem append : PTS M fun q : List α × List α => q.1 ++ q.2 := by
  have h : PTS M fun q : List α × List α => [q.1, q.2] :=
    (fst.pair (snd.pair (const ()))).recode fun _ => rfl
  exact (h.comp flatten).of_eq fun q => by simp

/-- Mapping a function with list values and concatenating, with an environment. -/
theorem flatMap {f : γ × α → List β} (hf : PTS M f) :
    PTS M fun q : γ × List α => q.2.flatMap fun a => f (q.1, a) :=
  ((map hf).comp flatten).of_eq fun _ => List.flatMap_def

/-- The sum of a list of numbers: the length of the concatenated ranges. -/
theorem sum : PTS M fun l : List ℕ => l.sum :=
  (((map' range).comp flatten).comp length).of_eq fun l => by
    rw [List.length_flatten, List.map_map]
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]

/-- The entry of a computed list at a computed index. -/
theorem getD₂ {L : α → List β} {I : α → ℕ} (hL : PTS M L) (hI : PTS M I) (d : β) :
    PTS M fun a => (L a).getD (I a) d :=
  (hL.pair hI).comp (getD d)

end PTS

/-! ### Parameterized problems -/

/-- Instances with a code, a size and a parameter. -/
structure Parameterized where
  /-- The instances. -/
  I : Type
  /-- The code of an instance. -/
  [code : Code I]
  /-- The size of an instance. -/
  size : I → ℕ
  /-- The parameter of an instance. -/
  param : I → ℕ

attribute [instance] Parameterized.code

/-- A parameterized decision problem. -/
structure ParamProblem extends Parameterized where
  /-- The yes-instances. -/
  Yes : I → Prop

/-- `t` is an FPT bound: `t x ≤ f (param x) * (size x + 1)^e`. -/
def FPTBound (P : Parameterized) (t : P.I → ℕ) : Prop :=
  ∃ (f : ℕ → ℕ) (e : ℕ), ∀ x, t x ≤ f (P.param x) * (P.size x + 1) ^ e

/-- `F` is computable in FPT time. -/
def FPTComputable (M : CostModel) (P : Parameterized) {β : Type} [Code β] (F : P.I → β) :
    Prop :=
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

/-- A polynomial bound in the size is an FPT bound. -/
theorem FPTBound.of_poly {P : Parameterized} {t : P.I → ℕ} {g : ℕ → ℕ} (hg : PolyBounded g)
    (h : ∀ x, t x ≤ g (P.size x)) : FPTBound P t :=
  let ⟨C, e, hC⟩ := hg
  ⟨fun _ => C, e, fun x => (h x).trans (hC _)⟩

/-- Polynomial time is FPT time when the codes of the instances have size polynomial in their
size. -/
theorem FPTComputable.of_pt {M : CostModel} {P : Parameterized} {β : Type} [Code β]
    {F : P.I → β} (h : PT M F) (hs : PolyIn (fun x => csize x) P.size) : FPTComputable M P F :=
  let ⟨t, ht, hp⟩ := h
  let ⟨C, e, hC⟩ := hp.comp (f := fun x => x) hs
  ⟨t, ht, fun _ => C, e, hC⟩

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
theorem FPTComputable.withParam {M : CostModel} {P : Parameterized} {β : Type} [Code β]
    {F : P.I → β} {κ : P.I → ℕ} {g : ℕ → ℕ} (hF : FPTComputable M P F)
    (hκ : ∀ x, P.param x ≤ g (κ x)) : FPTComputable M (P.withParam κ) F :=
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

/-- The identity reduction. -/
def FPTReduction.refl (M : CostModel) (P : ParamProblem) : FPTReduction M P P where
  map x := x
  correct _ := Iff.rfl
  computable := by
    obtain ⟨c, hc⟩ := M.ident (α := P.I)
    exact ⟨_, hc, fun _ => c, 0, fun _ => by simp⟩
  paramBound k := k
  param_le _ := le_rfl
  size_le := ⟨fun _ => 1, 1, fun x => by simp⟩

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

/-- **FPT many-one reductions compose.** The parameter bound of the composite is a monotone
majorant, since the parameter bound of the second reduction is applied to a bound, not to the
parameter itself. -/
def FPTReduction.trans {R : ParamProblem} (F : FPTReduction M P Q) (G : FPTReduction M Q R) :
    FPTReduction M P R where
  map x := G.map (F.map x)
  correct x := (F.correct x).trans (G.correct (F.map x))
  computable := by
    obtain ⟨tF, hF, fF, eF, hfF⟩ := F.computable
    obtain ⟨tG, hG, fG, eG, hfG⟩ := G.computable
    obtain ⟨fs, es, hfs⟩ := F.size_le
    refine ⟨_, M.comp hF hG,
      fun k => fF k + sup fG (F.paramBound k) * (fs k + 1) ^ eG, eF + es * eG, fun x => ?_⟩
    have h1 := hfF x
    have h2 := (hfG (F.map x)).trans (query_bound fG eG (F.param_le x) (hfs x))
    have h3 := succ_pow_le (s := P.size x) (Nat.le_add_right eF (es * eG))
    have h4 := succ_pow_le (s := P.size x) (Nat.le_add_left (es * eG) eF)
    calc tF x + tG (F.map x)
        ≤ fF (P.param x) * (P.size x + 1) ^ (eF + es * eG) +
            sup fG (F.paramBound (P.param x)) * (fs (P.param x) + 1) ^ eG *
              (P.size x + 1) ^ (eF + es * eG) :=
          Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _ h3))
            (h2.trans (Nat.mul_le_mul_left _ h4))
      _ = _ := by ring
  paramBound k := sup G.paramBound (F.paramBound k)
  param_le x := (G.param_le (F.map x)).trans (le_sup G.paramBound (F.param_le x))
  size_le := by
    obtain ⟨fs, es, hfs⟩ := F.size_le
    obtain ⟨gs, eg, hgs⟩ := G.size_le
    exact ⟨fun k => sup gs (F.paramBound k) * (fs k + 1) ^ eg, es * eg, fun x =>
      (hgs (F.map x)).trans (query_bound gs eg (F.param_le x) (hfs x))⟩

/-- **FPT is closed under FPT truth-table reductions.** -/
theorem TTReduction.fpt (R : TTReduction M P Q) (hQ : FPT M Q) : FPT M P := by
  obtain ⟨A, hA, tA, hrun, f, e, hf⟩ := hQ
  obtain ⟨tq, hq, fq, eq, hfq⟩ := R.computable
  obtain ⟨C, ec, hc⟩ := R.combine_runs
  obtain ⟨fs, es, hfs⟩ := R.size_le
  obtain ⟨fl, el, hfl⟩ := R.length_le
  obtain ⟨cm, hmap⟩ := M.mapList hrun
  have hmapA : ∀ x, (R.queries x).map A = (R.queries x).map Q.answer := fun x =>
    List.map_congr_left fun q _ => ParamProblem.eq_answer hA q
  have hrun' := M.comp (M.comp hq hmap) hc
  set B1 : ℕ → ℕ := fun k => sup f (R.paramBound k) * (fs k + 1) ^ e with hB1
  set E := eq + el + es * e + el * ec with hE
  refine ⟨fun x => R.combine ((R.queries x).map A), fun x => by beta_reduce; rw [hmapA, ← R.correct],
    _, hrun', fun k => fq k + cm * (fl k * B1 k + (fl k + 1)) + C * (fl k + 1) ^ ec, E,
    fun x => ?_⟩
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
  have b5 : cm * (((R.queries x).map tA).sum + (R.queries x).length + 1) ≤
      cm * (fl k * B1 k + (fl k + 1)) * (s + 1) ^ E := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [add_mul]
    omega
  calc tq x + cm * (((R.queries x).map tA).sum + (R.queries x).length + 1) +
        C * (((R.queries x).map A).length + 1) ^ ec
      ≤ fq k * (s + 1) ^ E + cm * (fl k * B1 k + (fl k + 1)) * (s + 1) ^ E +
          C * (fl k + 1) ^ ec * (s + 1) ^ E := by omega
    _ = _ := by ring

end Param

end HasseTreedepth
