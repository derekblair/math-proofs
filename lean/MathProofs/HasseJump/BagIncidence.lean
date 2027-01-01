import MathProofs.HasseJump.BagCompletion
import MathProofs.HasseJump.WidthContraction
import MathProofs.HasseJump.TriangleBags

/-! # Incidence orders for the width oracle

Use a fixed vertex set, one upper vertex per ordered pair. Absent
pairs give leaves. Loops, both directions of an edge and isolated
vertices require no preprocessing.
-/

namespace HasseJump.Frontier.Exact.Incidence
open HasseTreedepth Completion
open scoped Classical
noncomputable section

variable {V : Type} (G : V → V → Prop)

abbrev Points (V : Type) := V ⊕ (V × V)

def endpoint (p : V × V) := if G p.1 p.2 then p.2 else p.1

def lt : Points V → Points V → Prop
  | .inl x, .inr p => x = p.1 ∨ x = endpoint G p
  | _, _ => False

theorem flat {a b c} (h : lt G a b) (g : lt G b c) : False := by
  cases a <;> cases b <;> cases c <;> simp [lt] at h g

instance : IsStrictOrder _ (lt G) where
  irrefl _ h := flat G h h
  trans _ _ _ h g := (flat G h g).elim

theorem height : HeightLE (lt G) 2 := by
  refine heightLE_of_rank (Sum.elim (fun _ => 0) (fun _ => 1)) 1 ?_ ?_
  · rintro (x|p) (y|q) h <;> simp [lt] at h ⊢
  · rintro (x|p) <;> simp

theorem link {a b} (edge : lt G a b) : HasseAdj (lt G) a b :=
  .inl ⟨edge,fun _ h g => flat G h g⟩

variable [Fintype V] {k : ℕ}

theorem reflect (width : TreewidthLE (HasseAdj (lt G)) k) : TreewidthLE G k := by
  let f : Points V → V := Sum.elim id Prod.fst
  refine contract_stars f Sum.inl (fun _ => rfl) ?_ ?_ width
  · rintro (x|p)
    · exact .inl rfl
    · exact .inr (.inr (link G (.inl rfl)))
  · intro x y xy
    refine ⟨.inr (x,y),.inl y,rfl,rfl,Or.symm (link G ?_)⟩
    change y = x ∨ y = endpoint G (x,y)
    exact .inr (by simp [endpoint,xy])

theorem preserve (room : 2 ≤ k) (width : TreewidthLE G k) :
    TreewidthLE (HasseAdj (lt G)) k := by
  let J := fun x y => x = y ∨ G x y
  have loops : TreewidthLE J k := by
    obtain ⟨D⟩ := width
    refine ⟨⟨D.Node,D.finite,D.height,D.forest,D.bag,D.small,D.home,D.occurs,
      D.above,D.connected,?_⟩⟩
    rintro x y (rfl | e)
    · exact ⟨_,D.occurs x,D.occurs x⟩
    · exact D.edge _ _ e
  have adj (p : V × V) : J p.1 (endpoint G p) := by
    by_cases e : G p.1 p.2 <;> simp [J,endpoint,e]
  refine restrictWidth ?_ (TriangleBags.extend_width Prod.fst (endpoint G)
    loops adj (fun _ => room))
  rintro (x|p) (y|q) (a|b) <;> first
    | exact a.1
    | exact b.1
    | exact False.elim a.1
    | exact False.elim b.1

theorem iff_width (room : 2 ≤ k) : TreewidthLE (HasseAdj (lt G)) k ↔ TreewidthLE G k :=
  ⟨reflect G,preserve G room⟩

end
end HasseJump.Frontier.Exact.Incidence
