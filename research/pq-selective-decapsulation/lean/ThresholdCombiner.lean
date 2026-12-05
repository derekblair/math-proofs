import Mathlib.Data.Finset.Card

namespace ThresholdCombiner
set_option linter.unusedSectionVars false

variable {I X K : Type} [DecidableEq I]

/-- A key is computable from S if agreement on S forces it to agree. -/
def Uses (key : (I → X) → K) (S : Finset I) : Prop :=
  ∀ a b, (∀ i ∈ S, a i = b i) → key a = key b

/-- On full Cartesian support, computability by two available profiles
forces computability by their intersection. -/
theorem uses_inter (key : (I → X) → K) (S T : Finset I)
    (hs : Uses key S) (ht : Uses key T) :
    Uses key (S ∩ T) := by
  classical
  intro a b hab
  let c (i : I) := if i ∈ S then a i else b i
  have h1 : key a = key c := hs a c (fun i hi => by simp [c,hi])
  have h2 : key c = key b := ht c b (fun i hT => by
    by_cases hS : i ∈ S
    · simp [c,hS,hab i (Finset.mem_inter.mpr ⟨hS,hT⟩)]
    · simp [c,hS])
  exact h1.trans h2

theorem uses_empty (key : (I → X) → K) (he : Uses key ∅) :
    ∀ a b, key a = key b := by
  intro a b
  exact he a b (by simp)

def intersectAll (start : Finset I) (rest : List (Finset I)) : Finset I :=
  match rest with
  | [] => start
  | S :: ss => intersectAll (start ∩ S) ss

theorem uses_all (key : (I → X) → K) (start : Finset I)
    (hs : Uses key start) (rest : List (Finset I))
    (hr : ∀ S ∈ rest, Uses key S) :
    Uses key (intersectAll start rest) := by
  induction rest generalizing start with
  | nil => exact hs
  | cons S xs ih =>
    exact ih (start ∩ S) (uses_inter key start S hs (hr S (by simp)))
      (fun U hu => hr U (List.mem_cons_of_mem _ hu))

/-- Clearing the exact entropy ratio for an arbitrary numeric realization
scaled to natural units. The entropy inequality itself is in the written
proof; this lemma checks the arithmetic, including f and t truncations. -/
theorem derived_floor (n t f key helper info : ℕ)
    (hft : f ≤ t) (htn : t ≤ n) (hi : info ≤ key)
    (hcount : (n-f)*key ≤ (t-f)*(helper+info)) :
    (n-t)*key ≤ (t-f)*helper := by
  have hh : n-f = (n-t)+(t-f) := by omega
  have hm : (t-f)*info ≤ (t-f)*key := Nat.mul_le_mul_left _ hi
  rw [hh, Nat.add_mul, Nat.mul_add] at hcount
  omega

theorem external_floor (n t f key helper : ℕ)
    (hcount : (n-f)*key ≤ (t-f)*(helper+0)) :
    (n-f)*key ≤ (t-f)*helper := by simpa using hcount

/-- Exact cost comparison for integral field words. -/
theorem word_costs (n t f word : ℕ) (hft : f ≤ t) (htn : t ≤ n) :
    (n-f)*word = (n-t)*word + (t-f)*word := by
  rw [show n-f = (n-t)+(t-f) by omega, Nat.add_mul]

theorem fixed_example :
    (4-3)*256=32*8 ∧ (4-1)*256=96*8 ∧ (3-1)*256=512 ∧
      4*1088+32=4384 := by decide

#print axioms uses_inter
#print axioms uses_empty
#print axioms uses_all
#print axioms derived_floor
#print axioms external_floor
#print axioms word_costs
#print axioms fixed_example
end ThresholdCombiner
