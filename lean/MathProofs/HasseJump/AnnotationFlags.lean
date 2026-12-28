import MathProofs.HasseJump.AnnotationBoundary

/-! # The two halves of the boundary invariant at a fork -/

namespace HasseJump.Clique.Verifier
open Term

variable {V K X Y : Type}

def touches (g : Graph X (Ports K)) (b : Bool) (x y : X) : Prop :=
  if b then g.edge true x y else g.edge true y x

private theorem either (P : X ⊕ Y → Prop) :
    (∃ z, P z) ↔ (∃ x, P (.inl x)) ∨ (∃ y, P (.inr y)) := by
  constructor
  · rintro ⟨x | y,h⟩
    · exact .inl ⟨x,h⟩
    · exact .inr ⟨y,h⟩
  · rintro (⟨x,h⟩ | ⟨y,h⟩)
    · exact ⟨.inl x,h⟩
    · exact ⟨.inr y,h⟩

variable {p q : K → K → Prop} {g : Graph X (Ports K)} {a : Graph Y (Ports K)}

theorem clear_left (b : Bool) (x : X) :
    slot b ((Graph.splice p q g a).color (.inl x)) = true ↔
      slot b (g.color x) = true ∧ ¬ ∃ y, touches (Graph.splice p q g a) b (.inl x) (.inr y) := by
  cases b <;>
    simp [Graph.splice,Graph.rewrite,consume_iff,Graph.tagged,Graph.join,either,touches,pairing]

theorem clear_right (b : Bool) (y : Y) :
    slot b ((Graph.splice p q g a).color (.inr y)) = true ↔
      slot b (a.color y) = true ∧ ¬ ∃ x, touches (Graph.splice p q g a) b (.inr y) (.inl x) := by
  cases b <;>
    simp [Graph.splice,Graph.rewrite,consume_iff,Graph.tagged,Graph.join,either,touches,pairing]

variable [DecidableEq V] [DecidableEq K] [Fintype V]
  {S C : V → V → Bool} {l r : Term V K} {f : X → V} {h : Y → V}

theorem boundary_fork (ok : Feasible C S) (left : Named l f g) (right : Named r h a)
    (sep : ∀ x ∈ l.verts, x ∉ r.verts)
    (inside : Inside S (Sum.elim f h) (Graph.splice p q g a)) :
    Boundary S (.fork l r) (Sum.elim f h) (Graph.splice p q g a) ↔
      Boundary S l f g ∧ Boundary S r h a := by
  have first (b : Bool) (x : X) :
      (slot b ((Graph.splice p q g a).color (.inl x)) = true ↔ f x ∈ ports (.fork l r) S b) ↔
        (slot b (g.color x) = true ↔ f x ∈ ports l S b) := by
    apply boundary_step (t := fork l r) (u := l) (v := r) ok rfl
      (fun y hy e => sep y e hy) (left.mem x) b
      _ _ (fun y => touches (Graph.splice p q g a) b (.inl x) (.inr y)) h right.mem right.onto
    · intro y
      cases b with
      | false => exact inside (.inr y) (.inl x)
      | true => exact inside (.inl x) (.inr y)
    · intro y e
      cases b with
      | false => exact ((splice_left p q g a true x y).mp e).2.2.1
      | true => exact ((splice_right p q g a true x y).mp e).2.1
    · exact clear_left b x
  have second (b : Bool) (y : Y) :
      (slot b ((Graph.splice p q g a).color (.inr y)) = true ↔ h y ∈ ports (.fork l r) S b) ↔
        (slot b (a.color y) = true ↔ h y ∈ ports r S b) := by
    apply boundary_step (t := fork l r) (u := r) (v := l) ok
      (Finset.union_comm _ _) sep (right.mem y) b
      _ _ (fun x => touches (Graph.splice p q g a) b (.inr y) (.inl x)) f left.mem left.onto
    · intro x
      cases b with
      | false => exact inside (.inl x) (.inr y)
      | true => exact inside (.inr y) (.inl x)
    · intro x e
      cases b with
      | false => exact ((splice_right p q g a true x y).mp e).2.2.1
      | true => exact ((splice_left p q g a true x y).mp e).2.1
    · exact clear_right b y
  constructor
  · exact fun d => ⟨fun b x => (first b x).mp (d b (.inl x)),
      fun b y => (second b y).mp (d b (.inr y))⟩
  · rintro ⟨dl,dr⟩ b (x | y)
    · exact (first b x).mpr (dl b x)
    · exact (second b y).mpr (dr b y)

end HasseJump.Clique.Verifier
