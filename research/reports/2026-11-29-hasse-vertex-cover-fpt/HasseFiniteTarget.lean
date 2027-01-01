import VertexCoverFPTTarget

/-! Require finite alphabets on every work stack. At the pinned
Mathlib version `FinTM2.Γk₀Fin` covers only the input stack. -/
namespace HasseVertexCoverFPT
open Turing

def FiniteAlphabetFPT : Prop :=
  ∃ M : TM2ComputableAux Bool Bool, (∀ i, Finite (M.tm.Γ i)) ∧
    ∃ (f : ℕ → ℕ) (d : ℕ), Nat.Primrec f ∧
      ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
        Nonempty (TM2OutputsInTime M.tm ((encodeInput I).map M.inputAlphabet.symm)
          (some ((encodeCount (count I)).map M.outputAlphabet.symm))
          (f k * ((encodeInput I).length + 1)^d))

theorem FiniteAlphabetFPT.original (h : FiniteAlphabetFPT) : HasseCoverCountingFPT := by
  obtain ⟨M,_,r⟩ := h
  exact ⟨M,r⟩

/-- Keep the exponent visible and require a binary alphabet on every
stack of the same machine, including all its scratch stacks. -/
def BooleanTime (d : ℕ) : Prop :=
  ∃ M : TM2ComputableAux Bool Bool, (∀ i, Nonempty (M.tm.Γ i ≃ Bool)) ∧
    ∃ f : ℕ → ℕ, Nat.Primrec f ∧
      ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
        Nonempty (TM2OutputsInTime M.tm ((encodeInput I).map M.inputAlphabet.symm)
          (some ((encodeCount (count I)).map M.outputAlphabet.symm))
          (f k * ((encodeInput I).length + 1)^d))

theorem BooleanTime.mono {d e : ℕ} (h : BooleanTime d) (le : d ≤ e) : BooleanTime e := by
  obtain ⟨M,alph,f,prim,run⟩ := h
  refine ⟨M,alph,f,prim,?_⟩
  intro I k hk
  obtain ⟨⟨out,bound⟩⟩ := run I k hk
  exact ⟨⟨out,bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) le))⟩⟩

theorem BooleanTime.finite {d : ℕ} (h : BooleanTime d) : FiniteAlphabetFPT := by
  obtain ⟨M,alph,f,prim,run⟩ := h
  refine ⟨M,?_,f,d,prim,run⟩
  intro i
  obtain ⟨e⟩ := alph i
  exact Finite.of_injective e e.injective

theorem BooleanTime.original {d : ℕ} (h : BooleanTime d) : HasseCoverCountingFPT :=
  h.finite.original

theorem input_length (I : Input) : (encodeInput I).length = I.n + 1 + I.n * I.n := by
  simp [encodeInput, List.length_flatten,Function.comp_def,List.ofFn_const]
  omega

/-- The order scan and the factorial product both have an odd power
of the label count. Save one power in encoded length as soon as that
power is at least three. At degree one the unary prefix suffices. -/
theorem labels_odd_le (I : Input) (d : ℕ) :
    (I.n+1)^(2*d+1) ≤ ((encodeInput I).length+1)^(max 1 (2*d)) := by
  have h : I.n+1 ≤ (encodeInput I).length+1 := by rw [input_length]; omega
  cases d with
  | zero => simpa using h
  | succ d =>
    have cube : (I.n+1)^3 ≤ ((encodeInput I).length+1)^2 := by
      rw [input_length]
      ring_nf
      omega
    change (I.n+1)^(2*(d+1)+1) ≤ ((encodeInput I).length+1)^(max 1 (2*(d+1)))
    rw [show 2*(d+1)+1 = 2*d+3 by omega, show max 1 (2*(d+1)) = 2*d+2 by omega,
      pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) cube

end HasseVertexCoverFPT
