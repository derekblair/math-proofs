import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Adaptive decision trees with no depth bound. The stopping time is charged
only up to a specified cap, even on divergent branches. -/

noncomputable section
namespace C4Input

open Finset MeasureTheory
open scoped Classical

variable {Q R S : Type}

/-- Past replies are in reverse order. The seed fixes the entire strategy.
An action is either a verdict or another query. -/
abbrev Strategy (Q R : Type) := List R → Bool ⊕ Q

inductive Halts (a : Strategy Q R) (x : Q → R) : List R → Bool → ℕ → Prop
  | stop {h b} (done : a h = .inl b) : Halts a x h b 0
  | ask {h i b n} (next : a h = .inr i) (rest : Halts a x (x i :: h) b n) :
      Halts a x h b (n + 1)

theorem Halts.unique {a : Strategy Q R} {x : Q → R} {h b n c t}
    (left : Halts a x h b n) (right : Halts a x h c t) : b = c ∧ n = t := by
  induction left generalizing c t with
  | stop done =>
    cases right with
    | stop done' => exact ⟨Sum.inl.inj (done.symm.trans done'), rfl⟩
    | ask next _ => simp [done] at next
  | ask next _ ih =>
    cases right with
    | stop done => simp [done] at next
    | @ask _ j _ _ next' rest =>
      have hij := Sum.inr.inj (next.symm.trans next')
      subst j
      exact ⟨(ih rest).1, congrArg Nat.succ (ih rest).2⟩

def Accepts (a : Strategy Q R) (x : Q → R) (h : List R) := ∃ n, Halts a x h true n

def score (a : Strategy Q R) (x : Q → R) : ℝ := if Accepts a x [] then 1 else 0

def cost (m : ℕ) (a : Strategy Q R) (x : Q → R) : ℕ :=
  if h : ∃ n, ∃ b, Halts a x [] b n then min m (Nat.find h) else m

theorem cost_eq {a : Strategy Q R} {x : Q → R} {b n} (m : ℕ)
    (h : Halts a x [] b n) : cost m a x = min m n := by
  have hex : ∃ k, ∃ c, Halts a x [] c k := ⟨n,b,h⟩
  rw [cost, dite_eq_left hex]
  obtain ⟨c,hc⟩ := Nat.find_spec hex
  rw [(hc.unique h).2]

variable [Fintype S] {x : Q → R} {y : S → Q → R} {d : ℕ}

/-- A whole adaptive run is covered by the queries on its rejecting baseline path. -/
theorem cover (hd : ∀ i, #{s | y s i ≠ x i} ≤ d)
    {a : Strategy Q R} {h n} (run : Halts a x h false n) :
    #{s | Accepts a (y s) h} ≤ n * d := by
  generalize hb : false = b at run
  induction run with
  | @stop h b done =>
    subst b
    have hn (s : S) : ¬ Accepts a (y s) h := by
      rintro ⟨_,ha⟩
      cases ha with
      | stop yes => simp [done] at yes
      | ask next _ => simp [done] at next
    simp [hn]
  | @ask h i b n next _ ih =>
    specialize ih hb
    let D := univ.filter fun s => y s i ≠ x i
    let T := univ.filter fun s => Accepts a (y s) (x i :: h)
    have sub : (univ.filter fun s => Accepts a (y s) h) ⊆ D ∪ T := by
      intro s hs
      by_cases he : y s i = x i
      · apply mem_union_right
        obtain ⟨_,ha⟩ := (mem_filter.mp hs).2
        cases ha with
        | stop yes => simp [next] at yes
        | @ask _ j _ t hj rest =>
          have hij := Sum.inr.inj (next.symm.trans hj)
          subst j
          rw [he] at rest
          exact mem_filter.mpr ⟨mem_univ _, t, rest⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he⟩)
    exact (card_le_card sub).trans ((card_union_le D T).trans
      ((Nat.add_le_add (hd i) ih).trans (by rw [Nat.succ_mul, add_comm])))

private theorem perSeed (hd : ∀ i, #{s | y s i ≠ x i} ≤ d)
    {m : ℕ} (hs : Fintype.card S ≤ m * d) (a : Strategy Q R) :
    ∑ s, score a (y s) ≤ (Fintype.card S : ℝ) * score a x + d * (cost m a x : ℝ) := by
  have hall : #{s | Accepts a (y s) []} ≤ Fintype.card S := (card_filter_le _ _).trans_eq card_univ
  simp only [score, sum_boole]
  split
  · rw [mul_one]
    exact le_add_of_le_of_nonneg (by exact_mod_cast hall) (by positivity)
  · rename_i hn
    rw [mul_zero, zero_add, mul_comm]
    suffices #{s | Accepts a (y s) []} ≤ cost m a x * d by exact_mod_cast this
    unfold cost
    split
    · rename_i hex
      obtain ⟨b,hb⟩ := Nat.find_spec hex
      cases b
      · rw [← min_mul_mul_right]
        exact le_min (hall.trans hs) (cover hd hb)
      · exact (hn ⟨_,hb⟩).elim
    · exact hall.trans hs

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Strategy Q R)

/-- Probabilities of acceptance and the expected capped cost. -/
def probability (z : Q → R) := ∫ ω, score (A ω) z ∂μ

def expected (m : ℕ) (z : Q → R) := ∫ ω, (cost m (A ω) z : ℝ) ∂μ

/-- A gap against the uniform mixture of alternatives suffices. The measurability
conditions use integrability of bounded functions on a probability space. -/
structure Separates (m : ℕ) (z : Q → R) (w : S → Q → R) : Prop where
  baseline : Integrable (fun ω => score (A ω) z) μ
  alternatives : ∀ s, Integrable (fun ω => score (A ω) (w s)) μ
  time : Integrable (fun ω => (cost m (A ω) z : ℝ)) μ
  gap : (Fintype.card S : ℝ) * (probability μ A z + 1/3) ≤ ∑ s, probability μ A (w s)

/-- Average error at most one third under the balanced mixture of the baseline
and a uniformly chosen alternative. We clear the denominator |S|. -/
def MixtureErrorBound (z : Q → R) (w : S → Q → R) :=
  (Fintype.card S : ℝ) * probability μ A z + (∑ s, (1 - probability μ A (w s))) ≤
    2 * Fintype.card S / 3

theorem mixtureSeparates {m : ℕ}
    (hx : Integrable (fun ω => score (A ω) x) μ)
    (hy : ∀ s, Integrable (fun ω => score (A ω) (y s)) μ)
    (ht : Integrable (fun ω => (cost m (A ω) x : ℝ)) μ)
    (he : MixtureErrorBound μ A x y) : Separates μ A m x y := by
  refine ⟨hx,hy,ht,?_⟩
  unfold MixtureErrorBound at he
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at he
  linarith

/-- Integrate only after bounding divergence separately for each seed. -/
theorem coupling {m : ℕ} (hd : ∀ i, #{s | y s i ≠ x i} ≤ d)
    (hs : Fintype.card S ≤ m * d) (h : Separates μ A m x y) :
    (Fintype.card S : ℝ) ≤ 3 * d * expected μ A m x := by
  have hi := fun s (_ : s ∈ (univ : Finset S)) => h.alternatives s
  have bound := integral_mono (integrable_finsetSum univ hi)
    ((h.baseline.const_mul (Fintype.card S : ℝ)).add (h.time.const_mul (d : ℝ)))
    (fun ω => perSeed hd hs (A ω))
  simp only [Pi.add_apply] at bound
  rw [integral_finsetSum univ hi, integral_add (h.baseline.const_mul _)
    (h.time.const_mul _), integral_const_mul, integral_const_mul] at bound
  unfold expected
  have gap := h.gap
  unfold probability at gap
  linarith only [gap, bound]

end C4Input
