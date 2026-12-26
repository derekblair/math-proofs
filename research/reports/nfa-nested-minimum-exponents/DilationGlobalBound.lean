import OrdinaryDilation

namespace DilationGlobalBound
open OrdinaryDilation PositiveBlockWords FiniteCountingProducts

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

theorem sum_square_bound (s : List ℕ) : (s.map (·^2)).sum ≤ s.sum^2 := by
  induction s with
  | nil => decide
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons]
    nlinarith [Nat.zero_le (a*s.sum)]

theorem score_bounded (M : A → Counts Q) (I F : Finset Q) (C : ℕ)
    (hC : ∀ w, total (word M w) I F ≤ C*(w.length+1)^2)
    (w : List (Option A)) :
    score M I F w ≤ (C+1)*(w.length+1)^2 := by
  by_cases h : endPhase w .cut = .cut
  · obtain ⟨bs,rfl⟩ := (gate_iff w).1.mp h
    rw [score_on_blocks]
    split
    · have hlen := length_blocks bs
      have h₁ : bs.length ≤ (inflate bs).length := by omega
      have h₂ : (bs.map (fun b => b.1+1)).sum ≤ (inflate bs).length := by omega
      have h₃ := hC (bs.map Prod.snd)
      rw [List.length_map] at h₃
      have hm := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ h₁) 2)
      have hs := sum_square_bound (bs.map (fun b => b.1+1))
      simp only [List.map_map,Function.comp_def] at hs
      have hu := Nat.pow_le_pow_left (h₂.trans (Nat.le_succ _)) 2
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add (h₃.trans hm) (hs.trans hu)
    · exact Nat.zero_le _
  · rw [exact_score,ite_eq_right h]
    exact Nat.zero_le _

#print axioms score_bounded
end DilationGlobalBound
