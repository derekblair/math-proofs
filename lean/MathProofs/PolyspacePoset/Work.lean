import MathProofs.PolyspacePoset.Traversal
import MathProofs.PolyspacePoset.Matching

/-! Bound the total number of subset candidates in all inner scans,
charging even a leaf on q core labels for 2^q candidates. This measure
uses the same recursion and branching as the vector evaluator. -/

namespace PolyspacePoset

open Finset

variable {α : Type*}

def potential (q : ℕ) (M : List (α × α)) : ℚ := 4^q * discount M

def overhead (q : ℕ) : ℚ := (q + 1 : ℚ)^6

theorem overhead_mono {c d : ℕ} (h : c ≤ d) : overhead c ≤ overhead d :=
  pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1) _

private theorem overhead_step {q : ℕ} (hq : 2 ≤ q) :
    1 + 4 * overhead (q - q/2) ≤ overhead q := by
  let c := q - q/2
  have h : 4 * (c+1) ≤ 3 * (q+1) := by dsimp [c]; omega
  have h' : 4 * (c+1 : ℚ) ≤ 3 * (q+1 : ℚ) := by exact_mod_cast h
  have e := pow_le_pow_left₀ (by positivity) h' 6
  have one : 1 ≤ (c+1 : ℚ)^6 := one_le_pow₀ (by simp)
  change 1 + 4 * (c+1 : ℚ)^6 ≤ (q+1 : ℚ)^6
  rw [mul_pow,mul_pow] at e
  linarith

theorem balanced_powers {q c : ℕ} (h : 2*c ≤ q+1) :
    (4:ℚ)^c * 2^q ≤ 2 * 4^q := by
  rw [show (4:ℚ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable [DecidableEq α] [PartialOrder α] {Q : Finset α} {M : List (α × α)}

theorem Matching.scan_le (h : Matching Q M) : (2:ℚ)^Q.card ≤ potential Q.card M := by
  have le : M.length ≤ Q.card := by have := h.size; omega
  have e : (1/2 : ℚ)^Q.card ≤ discount M :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) le).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  unfold potential
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity))
  rw [← mul_pow]
  norm_num

variable [DecidableLT α]

theorem Matching.child_sum (h : Matching Q M) (b : Bool) :
    (∑ L ∈ ideals Q (Q.card/2), potential (side b Q L).card (keep (side b Q L) M)) ≤
      2 * potential Q.card M := by
  let c := Q.card - Q.card/2
  calc
    _ ≤ ∑ L ∈ ideals Q (Q.card/2), 4^c * discount (keep (side b Q L) M) := by
      refine sum_le_sum fun L hl => ?_
      have sz := (mem_ideals.mp hl).size
      have bal := (mem_ideals.mp hl).balance
      have le : (side b Q L).card ≤ c := by cases b <;> simp [side,c] <;> omega
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le)
        (by unfold discount; positivity)
    _ ≤ 4^c * (2^Q.card * discount M) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.ideal_sum b _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, potential, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (balanced_powers (by dsimp [c]; omega)) (by unfold discount; positivity)

def charging : Rules α where
  State _ := ℕ
  emptyCore Q _ := 2^Q.card
  oneCore Q _ := 2^Q.card
  start Q _ := 2^Q.card
  join _ _ _ left right acc := acc + (left + right)

def work (xs : List α) (fuel : ℕ) (Q A : Finset α) : ℕ := walk charging xs fuel Q A

variable {xs : List α}

theorem work_split (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (h : 2 ≤ Q.card)
    (fuel : ℕ) (A : Finset α) :
    work xs (fuel+1) Q A = 2^Q.card + ∑ L ∈ ideals Q (Q.card/2),
      (work xs fuel L (early (Q \ L) A) +
        work xs fuel (Q \ L) (A \ early (Q \ L) A)) := by
  unfold work
  rw [walk,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact sweep_sum hn hq (charging.step (walk charging xs fuel) Q A) id
    (fun L => work xs fuel L (early (Q \ L) A) + work xs fuel (Q \ L) (A \ early (Q \ L) A))
    (fun _ _ _ => rfl) ((2^Q.card) : ℕ)

/-- Induction principle for any family of restricted potentials. -/
theorem work_by {β : Type*} (valid : Finset α → β → Prop) (V : Finset α → β → ℚ)
    (next : Finset α → β → β)
    (scan : ∀ {S t}, valid S t → (2:ℚ)^S.card ≤ V S t)
    (restrict : ∀ {S t}, valid S t → ∀ T ⊆ S, valid T (next T t))
    (child : ∀ {S t}, valid S t → ∀ b : Bool,
      (∑ L ∈ ideals S (S.card/2), V (side b S L) (next (side b S L) t)) ≤ 2 * V S t)
    (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) {m : β} (hm : valid Q m)
    (fuel : ℕ) (A : Finset α) :
    (work xs fuel Q A : ℚ) ≤ overhead Q.card * V Q m := by
  have nn {S t} (h : valid S t) := (show (0:ℚ) ≤ 2^S.card by positivity).trans (scan h)
  induction fuel generalizing Q m A with
  | zero =>
    change ((2^Q.card : ℕ) : ℚ) ≤ _
    push_cast
    exact (scan hm).trans (le_mul_of_one_le_left (nn hm)
      (one_le_pow₀ (by simp)))
  | succ fuel ih =>
    by_cases big : 2 ≤ Q.card
    swap
    · have leaf : work xs (fuel+1) Q A = 2^Q.card := by
        rw [work,walk]
        split
        · rfl
        · rw [ite_eq_left (by omega)]
          rfl
      rw [leaf]
      push_cast
      exact (scan hm).trans (le_mul_of_one_le_left (nn hm)
        (one_le_pow₀ (by simp)))
    let c := Q.card - Q.card/2
    have cost (S : Finset α) (sub : S ⊆ Q) (sc : S.card ≤ c) (B : Finset α) :
        (work xs fuel S B : ℚ) ≤ overhead c * V S (next S m) :=
      (ih (sub.trans hq) (restrict hm S sub) B).trans
        (mul_le_mul_of_nonneg_right (overhead_mono sc) (nn (restrict hm S sub)))
    have bound (b : Bool) (F : Finset α → Finset α) :
        (∑ L ∈ ideals Q (Q.card/2), (work xs fuel (side b Q L) (F L) : ℚ)) ≤
          overhead c * (2 * V Q m) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (child hm b) (by unfold overhead; positivity))
      rw [mul_sum]
      refine sum_le_sum fun L hl => cost _ ?_ ?_ _
      · cases b
        · exact (mem_ideals.mp hl).sub
        · exact sdiff_subset
      · have sz := (mem_ideals.mp hl).size
        have bal := (mem_ideals.mp hl).balance
        cases b <;> simp [side,c] <;> omega
    rw [work_split hn hq big, Nat.cast_add,Nat.cast_sum]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,sum_add_distrib]
    apply le_trans (add_le_add (scan hm) (add_le_add
      (bound false (fun L => early (Q \ L) A)) (bound true (fun L => A \ early (Q \ L) A))))
    apply le_trans _ (mul_le_mul_of_nonneg_right (overhead_step big)
      (nn hm))
    dsimp [c]
    exact le_of_eq (by ring)

theorem work_bound (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (hm : Matching Q M)
    (fuel : ℕ) (A : Finset α) :
    (work xs fuel Q A : ℚ) ≤ overhead Q.card * potential Q.card M := by
  exact work_by Matching (fun S t => potential S.card t) keep
    (fun h => h.scan_le) (fun h T _ => h.restrict T) (fun h => h.child_sum)
    hn hq hm fuel A

end PolyspacePoset
