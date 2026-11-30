import Lean
namespace SixMarkWidth

theorem finite_width_separator (n : Nat) (L R : Nat → Nat)
    (atomL : L 0 ≤ 512) (atomR : R n ≤ 512)
    (bound : ∀ i, i ≤ n → L i + R i ≤ 1024) :
    (∃ i, i ≤ n ∧ L i ≤ 512 ∧ R i ≤ 512) ∨
    (∃ i, i < n ∧ L i ≤ 512 ∧ 512 < L (i+1) ∧ R (i+1) ≤ 512) := by
  induction n with
  | zero =>
    exact Or.inl ⟨0, by omega, atomL, atomR⟩
  | succ n ih =>
    by_cases last : L (n+1) ≤ 512
    · exact Or.inl ⟨n+1, by omega, last, atomR⟩
    by_cases prev : L n ≤ 512
    · exact Or.inr ⟨n, by omega, prev, by omega, atomR⟩
    have rn : R n ≤ 512 := by
      have hn := bound n (by omega)
      omega
    rcases ih rn (fun i hi => bound i (by omega)) with ⟨i,hi,l,r⟩ | ⟨i,hi,l,f,g⟩
    · exact Or.inl ⟨i,by omega,l,r⟩
    · exact Or.inr ⟨i,by omega,l,f,g⟩

#print axioms SixMarkWidth.finite_width_separator
end SixMarkWidth
