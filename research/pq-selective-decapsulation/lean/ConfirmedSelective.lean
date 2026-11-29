import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

open scoped BigOperators
namespace ConfirmedSelective
set_option linter.unusedSectionVars false

variable {K Tag : Type} [DecidableEq K] [DecidableEq Tag]

def unanimous : List K → Option K
  | [] => none
  | first :: rest =>
    if ∀ z ∈ rest, z = first then some first else none

theorem unanimous_eq {xs : List K} {actual answer : K}
    (hactual : actual ∈ xs) (h : unanimous xs = some answer) :
    answer = actual := by
  cases xs with
  | nil => simp at hactual
  | cons first rest =>
    change (if ∀ z ∈ rest, z = first then some first else none) = some answer at h
    by_cases hsame : ∀ z ∈ rest, z = first
    · rw [if_pos hsame] at h
      have he : first = answer := Option.some.inj h
      rcases List.mem_cons.mp hactual with h0 | ht
      · exact he.symm.trans h0.symm
      · exact he.symm.trans (hsame actual ht).symm
    · rw [if_neg hsame] at h
      simp at h

theorem unanimous_complete {xs : List K} {actual : K}
    (hactual : actual ∈ xs) (ht : ∀ z ∈ xs, z = actual) :
    unanimous xs = some actual := by
  cases xs with
  | nil => simp at hactual
  | cons first rest =>
    have hfirst : first = actual := ht first (by simp)
    have hsame : ∀ z ∈ rest, z = first :=
      fun z hz => (ht z (List.mem_cons_of_mem _ hz)).trans hfirst.symm
    change (if ∀ z ∈ rest, z = first then some first else none) = some actual
    rw [if_pos hsame, hfirst]

def retained (wanted : Tag) (candidates : List (Tag × K)) : List K :=
  (candidates.filter (fun z => z.1 = wanted)).map Prod.snd

theorem false_value_never {candidates : List (Tag × K)}
    {wanted : Tag} {actual answer : K}
    (htrue : (wanted,actual) ∈ candidates)
    (h : unanimous (retained wanted candidates) = some answer) :
    answer = actual := by
  apply unanimous_eq _ h
  unfold retained
  exact List.mem_map.mpr ⟨(wanted,actual), List.mem_filter.mpr ⟨htrue, by simp⟩,rfl⟩

theorem wrong_tag_suppresses {sent wanted : Tag} (known : sent ≠ wanted)
    (key : K) : retained wanted [(sent,key)] = [] := by
  simp [retained,known]

/-- Basic covering-design lower bound when every admissible error placement
must be avoided by at least one chosen reconstruction profile. -/
theorem covering_bound {X S : Type} [DecidableEq X]
    (bad : Finset X) (profiles : Finset S) (avoided : S → Finset X) (cap : ℕ)
    (hc : bad ⊆ profiles.biUnion avoided)
    (h : ∀ p ∈ profiles, (avoided p).card ≤ cap) :
    bad.card ≤ profiles.card * cap := by
  calc
    bad.card ≤ (profiles.biUnion avoided).card := Finset.card_le_card hc
    _ ≤ ∑ p ∈ profiles, (avoided p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ profiles, cap := Finset.sum_le_sum h
    _ = _ := by simp

theorem four_fixture :
    Nat.choose 4 3 = 4 ∧ 4*1088 + 32 + 16 = 4400 ∧
      4*1088 + 64 = 4416 ∧ 4416-4400 = 16 ∧
      5*1088 + 64 = 5504 ∧ 3+1<3+2*1 := by decide

/-- The public coefficients are one-for-one with the additional
systematic offsets in the lower-degree description. -/
theorem reparam_cost (n t ell word : ℕ) (he : ell ≤ t) (ht : t ≤ n) :
    (n-t)*word + (t-ell)*word = (n-ell)*word := by
  rw [← Nat.add_mul, show (n-t)+(t-ell)=n-ell by omega]

theorem hidden_word_loss (t f ell : ℕ) (hf : f ≤ t) (he : ell ≤ t) :
    (t-f) - (ell-f) = min (t-ell) (t-f) := by omega

#print axioms reparam_cost
#print axioms hidden_word_loss
#print axioms unanimous_eq
#print axioms unanimous_complete
#print axioms false_value_never
#print axioms wrong_tag_suppresses
#print axioms covering_bound
#print axioms four_fixture
end ConfirmedSelective
