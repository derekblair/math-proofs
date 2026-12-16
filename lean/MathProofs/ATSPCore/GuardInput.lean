import MathProofs.ATSPCore.ReachBits
import MathProofs.ATSPCore.Accounting
import MathProofs.ATSPCore.Boolean
import Mathlib.Data.Fintype.Sum

/-! Guard ports for the actual bounded-sequence enumeration. Bounds
on the three set sizes follow from generation, even with repeats. -/
noncomputable section
namespace ATSPCore.Guard
open Circuit Finset
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I] {L : ℕ}

lemma setting_size {f : Fixed V I} {k : ℕ} (h : f ∈ settings V I k) : f.H.card ≤ k := by
  induction k generalizing f with
  | zero =>
    simp [settings,sequenceSet] at h
    simp [h]
  | succ k ih =>
    rw [settings,sequenceSet] at h
    rcases mem_union.mp h with old|new
    · exact Nat.le_succ_of_le (ih old)
    obtain ⟨⟨e,z⟩,m,rfl⟩ := mem_image.mp new
    exact (card_insert_le ..).trans (Nat.succ_le_succ (ih (mem_product.mp m).2))

structure Guess (V I : Type) [Fintype V] [Fintype I] (L : ℕ) where
  P : Parts V
  A : Finset I
  W : Finset (I × I)
  B : Finset (V × V)
  f : Fixed V I
  links : W ∈ smallSets (I × I) (A.card-1)
  pins : B ∈ smallSets (V × V) W.card
  rows : f ∈ settings V I (fixBudget A W L)

abbrev Port (V I : Type) := V ⊕ V ⊕ I ⊕ I × I ⊕ V × V ⊕ V ⊕ V × Option I ⊕ V × V

def encode (P : Parts V) (A : Finset I) (W : Finset (I × I)) (B : Finset (V × V))
    (f : Fixed V I) : Port V I → Bool
  | .inl u => decide (u ∈ P.R)
  | .inr (.inl v) => decide (v ∈ P.U)
  | .inr (.inr (.inl i)) => decide (i ∈ A)
  | .inr (.inr (.inr (.inl e))) => decide (e ∈ W)
  | .inr (.inr (.inr (.inr (.inl e)))) => decide (e ∈ B)
  | .inr (.inr (.inr (.inr (.inr (.inl u))))) => decide (u ∈ f.H)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (u,o))))))) => decide (f.r u = o)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (u,v))))))) => decide (f.t u = v)

def input (d : Guess V I L) := encode d.P d.A d.W d.B d.f

abbrev G (V I : Type) [Fintype V] [Fintype I] (L : ℕ) :=
  given (input (V := V) (I := I) (L := L))

lemma row (v : V) : Has (G V I L) 0 (fun d => v ∈ d.P.R) :=
  Has.input ⟨.inl v,by ext; simp [input,encode]⟩
lemma col (v : V) : Has (G V I L) 0 (fun d => v ∈ d.P.U) :=
  Has.input ⟨.inr (.inl v),by ext; simp [input,encode]⟩
lemma active (i : I) : Has (G V I L) 0 (fun d => i ∈ d.A) :=
  Has.input ⟨.inr (.inr (.inl i)),by ext; simp [input,encode]⟩
lemma link (e : I × I) : Has (G V I L) 0 (fun d => e ∈ d.W) :=
  Has.input ⟨.inr (.inr (.inr (.inl e))),by ext; simp [input,encode]⟩
lemma pin (e : V × V) : Has (G V I L) 0 (fun d => e ∈ d.B) :=
  Has.input ⟨.inr (.inr (.inr (.inr (.inl e)))),by ext; simp [input,encode]⟩
lemma fixed (v : V) : Has (G V I L) 0 (fun d => v ∈ d.f.H) :=
  Has.input ⟨.inr (.inr (.inr (.inr (.inr (.inl v))))),by ext; simp [input,encode]⟩
lemma opt (v : V) (o : Option I) : Has (G V I L) 0 (fun d => d.f.r v = o) :=
  Has.input ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (v,o))))))),by ext; simp [input,encode]⟩
lemma target (v u : V) : Has (G V I L) 0 (fun d => d.f.t v = u) :=
  Has.input ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (v,u))))))),by ext; simp [input,encode]⟩

end ATSPCore.Guard
