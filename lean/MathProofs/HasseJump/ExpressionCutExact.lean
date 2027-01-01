import MathProofs.HasseJump.ExpressionCutBuild
import MathProofs.HasseJump.LinearPins

/-! # Exact criterion for a palette with separated unions

A positive sibling budget suffices on its own. At the root all
outside rows are empty, even for a disconnected graph.
-/

namespace HasseJump.Clique.Search.Cuts
open Finset Term

variable {V : Type} [DecidableEq V] [Fintype V] {G : V → V → Prop} [DecidableRel G]
  {d : Bool} {k b : ℕ}

def cost (b n : ℕ) := max 1 (n * (toll b+1) - toll b)

theorem Plan.present (p : Plan G k b univ) (pos : 0 < b)
    (irr : ∀ x, ¬ G x x) (sym : d = false → ∀ x y, G x y → G y x) :
    ∃ t : Term V (Fin b), t.Presents d G ∧ Separated t ∧ t.nodes ≤ cost b (Fintype.card V) := by
  let g : V → Fin b := fun _ => ⟨0,pos⟩
  have names : Names G univ g := by
    intro x _ y _
    exact iff_of_true rfl ((same G).mpr (by simp))
  rcases (univ : Finset V).eq_empty_or_nonempty with e | ne
  · have none (x : V) : False := by have h := mem_univ x; rw [e] at h; exact notMem_empty x h
    exact ⟨.empty ⟨0,pos⟩,⟨trivial,fun x => (none x).elim,fun x => (none x).elim⟩,
      trivial,le_max_left _ _⟩
  obtain ⟨t,h⟩ := p.draw irr pos names
  have arcs (x y) := h.arcs x (mem_univ _) y (mem_univ _)
  have sz := h.size ne
  rw [card_univ] at sz
  refine ⟨t,⟨h.valid,?_,?_⟩,h.separate,le_max_of_le_right (by omega)⟩
  · simp [h.support]
  · intro x y
    cases d with
    | true => exact arcs x y
    | false =>
      rw [symmetric_read,arcs,arcs]
      exact ⟨fun h => h.elim id (sym rfl _ _),Or.inl⟩

def Admissible (d : Bool) (G : V → V → Prop) (b : ℕ) :=
  ∃ t : Term V (Fin b), t.Presents d G ∧ Separated t

omit [DecidableEq V] [Fintype V] in
theorem positive (t : Term V (Fin b)) : 0 < b := by
  induction t with
  | empty i => exact Nat.zero_lt_of_lt i.isLt
  | leaf _ i => exact Nat.zero_lt_of_lt i.isLt
  | fork _ _ ih _ => exact ih
  | paint _ _ _ ih => exact ih
  | link _ _ _ ih => exact ih

theorem exact_iff (irr : ∀ x, ¬ G x x) (sym : d = false → ∀ x y, G x y → G y x) :
    Admissible d G b ↔ 0 < b ∧ Plan G b b univ := by
  constructor
  · rintro ⟨t,h,s⟩
    have plan := separate_plan h.context s
    rw [eq_univ_of_forall h.2.1] at plan
    exact ⟨positive t,plan⟩
  · rintro ⟨pos,p⟩
    obtain ⟨t,h,s,_⟩ := p.present pos irr sym
    exact ⟨t,h,s⟩

theorem doubling {u : Term V (Fin k)} (p : u.Presents d G)
    (irr : ∀ x, ¬ G x x) (sym : d = false → ∀ x y, G x y → G y x) :
    ∃ t : Term V (Fin (k+k)), t.Presents d G ∧ Separated t ∧
      t.nodes ≤ cost (k+k) (Fintype.card V) :=
  (necessary p).present (by have := positive u; omega) irr sym

end HasseJump.Clique.Search.Cuts
