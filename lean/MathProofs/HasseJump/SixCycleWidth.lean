import MathProofs.HasseJump.SixCycle
import MathProofs.HasseJump.Relabel
import MathProofs.HasseJump.TriangleBags

/-! # Width of the six-cycle construction

Double the source bags first. For each arc add the four private vertices
one at a time, triangulating the cycle from its original lower endpoint.
The chords are used only to locate bags.
-/

namespace HasseJump.SixCycle
open Finset HasseTreedepth URMTreewidth TriangleBags

variable {V : Type} [DecidableEq V] (D : Digraph V) {t : ℕ}

private abbrev Stages :=
  ((((V × Bool) ⊕ ↥D.arcs) ⊕ ↥D.arcs) ⊕ ↥D.arcs) ⊕ ↥D.arcs

/-- Walking back from the original upper endpoint, the new vertices
are the lower and upper copies of b, then the lower and upper copies of a. -/
private def place : Vertex D ≃ Stages D where
  toFun
    | (.inl v,c) => .inl (.inl (.inl (.inl (v,c))))
    | (.inr (e,true),false) => .inl (.inl (.inl (.inr e)))
    | (.inr (e,true),true) => .inl (.inl (.inr e))
    | (.inr (e,false),false) => .inl (.inr e)
    | (.inr (e,false),true) => .inr e
  invFun
    | .inl (.inl (.inl (.inl (v,c)))) => (.inl v,c)
    | .inl (.inl (.inl (.inr e))) => (.inr (e,true),false)
    | .inl (.inl (.inr e)) => (.inr (e,true),true)
    | .inl (.inr e) => (.inr (e,false),false)
    | .inr e => (.inr (e,false),true)
  left_inv := by
    rintro ⟨i,c⟩
    rcases i with v | ⟨e,b⟩
    · rfl
    · cases b <;> cases c <;> rfl
  right_inv := by
    rintro ((((⟨v,c⟩|e)|e)|e)|e) <;> rfl

theorem width (h : TreewidthLE D.underlying.Adj t) :
    TreewidthLE (HasseAdj (rel D)) (2*t+1) := by
  obtain ⟨T⟩ := h
  have room (e : ↥D.arcs) : 2 ≤ 2*t+1 := by
    obtain ⟨i,hu,hv⟩ := T.edge e.val.1 e.val.2 (Or.inl e.property)
    have big : ¬ (T.bag i).card ≤ 1 :=
      fun small => D.loopless _ e.property (card_le_one.mp small _ hu _ hv)
    have := T.small i
    omega
  let G : (V × Bool) → (V × Bool) → Prop := fun x y =>
    x.1 = y.1 ∨ D.underlying.Adj x.1 y.1
  let l := fun e : ↥D.arcs => (e.val.1,false)
  let r := fun e : ↥D.arcs => (e.val.2,true)
  let l₁ : ↥D.arcs → (V × Bool) ⊕ ↥D.arcs := fun e => .inl (l e)
  let l₂ : ↥D.arcs → ((V × Bool) ⊕ ↥D.arcs) ⊕ ↥D.arcs := fun e => .inl (l₁ e)
  let l₃ : ↥D.arcs → (((V × Bool) ⊕ ↥D.arcs) ⊕ ↥D.arcs) ⊕ ↥D.arcs :=
    fun e => .inl (l₂ e)
  have w₀ : TreewidthLE G (2*t+1) :=
    ⟨doubleBags T (Equiv.refl _) G (fun _ _ hxy => hxy)⟩
  have w₁ := extend_width l r w₀ (fun e => Or.inr (Or.inl e.property)) room
  have w₂ := extend_width l₁ Sum.inr w₁ (fun _ => Or.inl rfl) room
  have w₃ := extend_width l₂ Sum.inr w₂ (fun _ => Or.inl rfl) room
  have w₄ := extend_width l₃ Sum.inr w₃ (fun _ => Or.inl rfl) room
  let H : Stages D → Stages D → Prop :=
    TriangleBags.extend (TriangleBags.extend (TriangleBags.extend
      (TriangleBags.extend G l r) l₁ Sum.inr) l₂ Sum.inr) l₃ Sum.inr
  have sym₀ : ∀ x y, G x y → G y x := by
    rintro x y (eq|hxy)
    · exact Or.inl eq.symm
    · exact Or.inr hxy.symm
  have sym : ∀ x y, H x y → H y x :=
    extend_symm l₃ Sum.inr (extend_symm l₂ Sum.inr (extend_symm l₁ Sum.inr
      (extend_symm l r sym₀)))
  have hit (x y : Vertex D) (hxy : rel D x y) : H (place D x) (place D y) := by
    rcases x with ⟨i,c⟩
    rcases y with ⟨j,d⟩
    change c = false ∧ d = true ∧ (i = j ∨ cross D i j) at hxy
    obtain ⟨rfl,rfl,hij⟩ := hxy
    rcases hij with eq | ⟨e,via⟩
    · subst j
      rcases i with v | ⟨e,b⟩
      · exact Or.inl rfl
      · cases b <;> exact Or.inr rfl
    · rcases via with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl e.property)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
  refine treewidthLE_comap (G := H) (place D) ?_ w₄
  rintro x y (hxy|hyx)
  · exact hit x y hxy.1
  · exact sym _ _ (hit y x hyx.1)

end HasseJump.SixCycle
