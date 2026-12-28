import MathProofs.HasseJump.SignedSccReach

/-! # Minimality among partitions into ordered layers

A layer assignment may use the same number for incomparable components.
It cannot split a strong component when every usable cover must remain
inside a layer and comparisons must go weakly forwards.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram Relation
open Targets (Source)

variable (x : Source)

def Layers (f : Fin x.1.code.N → ℕ) : Prop :=
  (∀ a b, x.1.code.rel a b → f a ≤ f b) ∧
  ∀ a b, Covers x.1.code.rel a b → 0 ≤ wt x (a,b) → f a = f b

theorem label_layers : Layers x (fun a => label x a.val) := ⟨mono x,tie x⟩

theorem layers_mono {f : Fin x.1.code.N → ℕ} (ok : Layers x f)
    {a b : Fin x.1.code.N} (p : Reach x a b) : f a ≤ f b := by
  have one (i j : Fin x.1.code.N)
      (e : i = j ∨ x.1.code.rel i j ∨ (Covers x.1.code.rel j i ∧ 0 ≤ wt x (j,i))) :
      f i ≤ f j := by
    rcases e with rfl | lt | ⟨cov,g⟩
    · exact le_rfl
    · exact ok.1 i j lt
    · exact (ok.2 j i cov g).ge
  unfold Reach at p
  induction p with
  | single e => exact one _ _ e
  | tail _ e ih => exact ih.trans (one _ _ e)

theorem forced_iff (a b : Fin x.1.code.N) :
    label x a.val = label x b.val ↔ ∀ f, Layers x f → f a = f b := by
  constructor
  · intro eq f ok
    obtain ⟨p,q⟩ := (same_iff x a b).mp eq
    exact le_antisymm (layers_mono x ok p) (layers_mono x ok q)
  · intro all
    exact all _ (label_layers x)

end HasseJump.Clique.Active.Scc
