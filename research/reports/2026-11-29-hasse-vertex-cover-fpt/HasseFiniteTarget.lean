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

end HasseVertexCoverFPT
