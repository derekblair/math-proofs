import Mathlib
import Mathlib.Computability.TuringMachine.Computable

/-! Exact machine-level target for the Hasse vertex-cover counting theorem.
This file declares the target proposition, not a proof of it. -/
namespace HasseVertexCoverFPT
open Turing

structure Input where
  n : ℕ
  ltTable : Fin n → Fin n → Bool
  irrefl : ∀ i, ltTable i i = false
  trans : ∀ {i j k}, ltTable i j = true → ltTable j k = true → ltTable i k = true

def linearExtension (I : Input) (e : Equiv.Perm (Fin I.n)) : Prop :=
  ∀ i j, I.ltTable i j = true → e i < e j

noncomputable def count (I : Input) : Nat := by
  classical
  exact (Finset.univ.filter (linearExtension I)).card

def hasse (I : Input) (i j : Fin I.n) : Prop :=
  I.ltTable i j = true ∧ ¬ ∃ v, I.ltTable i v = true ∧ I.ltTable v j = true

def cover (I : Input) (H : Finset (Fin I.n)) : Prop :=
  ∀ i j, hasse I i j → i ∈ H ∨ j ∈ H

def hasCoverAtMost (I : Input) (k : ℕ) : Prop :=
  ∃ H : Finset (Fin I.n), cover I H ∧ H.card ≤ k

/-- Unary length followed by an actual explicit Boolean matrix. -/
def encodeInput (I : Input) : List Bool :=
  List.replicate I.n true ++ [false] ++
    (List.ofFn fun i : Fin I.n => List.ofFn (I.ltTable i)).flatten

def encodeCount (c : ℕ) : List Bool :=
  (Nat.digits 2 c).map (fun d => d == 1)

/-- Exact deterministic fixed-parameter time in the Hasse cover number.
A single machine is required for all input sizes and parameter values.
A primitive-recursive parameter multiplier is enough for the proposed
algorithm, and makes the specification at least as strong as usual FPT. -/
def HasseCoverCountingFPT : Prop :=
  ∃ M : TM2ComputableAux Bool Bool, ∃ (f : ℕ → ℕ) (d : ℕ),
    Nat.Primrec f ∧
    ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
      Nonempty (TM2OutputsInTime M.tm ((encodeInput I).map M.inputAlphabet.symm)
        (some ((encodeCount (count I)).map M.outputAlphabet.symm))
        (f k * ((encodeInput I).length + 1)^d))

theorem count_at_most_factorial (I : Input) : count I ≤ I.n.factorial := by
  classical
  unfold count
  calc
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin I.n))).card :=
      Finset.card_filter_le _ _
    _ = I.n.factorial := by simp [Fintype.card_perm]

theorem hasseCover_at_most_n (I : Input) : hasCoverAtMost I I.n := by
  exact ⟨Finset.univ, fun _ _ _ => Or.inl (Finset.mem_univ _), by simp⟩

#print axioms count_at_most_factorial
#print axioms hasseCover_at_most_n
end HasseVertexCoverFPT
