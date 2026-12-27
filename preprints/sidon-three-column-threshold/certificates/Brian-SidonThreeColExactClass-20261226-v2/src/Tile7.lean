import Mathlib
open Finset
set_option maxHeartbeats 0
namespace ThreeColLower

def indicator (A : Finset ℕ) (n : ℕ) : ℕ := if n ∈ A then 1 else 0

def term (A : Finset ℕ) (n c : ℕ) : ℕ :=
  if c ≤ n then indicator A (n-c) else 0

theorem no_tile7 (A : Finset ℕ) (b : ℕ) (hb : 1≤b ∧ b≤6)
  (cover : ∀ n < 10, ∃ a ∈ A, ∃ c ∈ ({0,b,7} : Finset ℕ), a+c=n)
  (uniq : ∀ a∈A, ∀ c∈({0,b,7}:Finset ℕ), ∀ d∈A, ∀ e∈({0,b,7}:Finset ℕ),
    a+c=d+e → a=d ∧ c=e) : False := by
  have eqn (n : ℕ) (hn : n<10) :
      term A n 0 + term A n b + term A n 7 = 1 := by
    let B : Finset ℕ := {0,b,7}
    let C := B.filter (fun c => c≤n ∧ n-c∈A)
    obtain ⟨a,ha,c,hc,he⟩ := cover n hn
    have hcm : c∈C := by
      refine mem_filter.mpr ⟨hc,?_,?_⟩
      · omega
      · rwa [show n-c=a by omega]
    have hC : C = {c} := by
      ext e
      constructor
      · intro hm
        rcases mem_filter.mp hm with ⟨hB,hlt,hA⟩
        have hh := uniq (n-e) hA e hB a ha c hc (by omega)
        simpa using hh.2
      · intro hm
        have hec : e=c := by simpa using hm
        subst e
        exact hcm
    have hcard : C.card=1 := by simp [hC]
    have hsum' : 1 = ∑ c ∈ B, term A n c := by
      calc
        1 = C.card := hcard.symm
        _ = ∑ c ∈ B, (if c≤n ∧ n-c∈A then 1 else 0) := card_filter _ _
        _ = ∑ c ∈ B, term A n c := by
          apply sum_congr rfl
          intro c _
          by_cases h : c≤n <;> simp [term,indicator,h]
    have h01 : 0 ∉ ({b,7}:Finset ℕ) := by
      have hn : 0 ≠ b := by omega
      simp [hn]
    have h17 : b ∉ ({7}:Finset ℕ) := by
      have hn : b ≠ 7 := by omega
      simp [hn]
    change 1 = ∑ c ∈ ({0,b,7}:Finset ℕ), term A n c at hsum'
    rw [sum_insert h01,sum_insert h17,sum_singleton] at hsum'
    omega
  have h0 := eqn 0 (by decide)
  have h1 := eqn 1 (by decide)
  have h2 := eqn 2 (by decide)
  have h3 := eqn 3 (by decide)
  have h4 := eqn 4 (by decide)
  have h5 := eqn 5 (by decide)
  have h6 := eqn 6 (by decide)
  have h7 := eqn 7 (by decide)
  have h8 := eqn 8 (by decide)
  have h9 := eqn 9 (by decide)
  have hb1 := hb.1
  have hb6 := hb.2
  interval_cases b <;> norm_num [term] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> omega

end ThreeColLower
#print axioms ThreeColLower.no_tile7
