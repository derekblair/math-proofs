import URMSourceSlots
import URMAlignment

namespace URMForestLift.Reduction.Numbering
open Summary.Bits
noncomputable section
variable {V U E : Type} {m n j k t : ℕ}

def scaled (φ : ℚ ↪o ℚ) (s : ℕ ×ₗ Bool) := Piece.move φ (rational s)

/-- It suffices to check incidence and score on each occurrence of each
input separately. The common scale may have gaps between consecutive pins. -/
def present {a c : Set E} (dis : Disjoint a c) (l : Fin m ≃ ↥a) (r : Fin j ≃ ↥c)
    (slot : V → Option U) (inj : PartialInjection slot) (φ : ℚ ↪o ℚ)
    (P : Fin (m+j) → V × V) (S : Fin (m+j) → ℕ ×ₗ Bool) (q : E → U × U) (w : E → ℚ ×ₗ Bool)
    (left : ∀ i, let h := finSumFinEquiv (.inl i : Fin m ⊕ Fin j);
      Same ((P h).map slot slot) ((q (l i).val).map some some) ∧
      w (l i).val = scaled φ (S h))
    (right : ∀ i, let h := finSumFinEquiv (.inr i : Fin m ⊕ Fin j);
      Same ((P h).map slot slot) ((q (r i).val).map some some) ∧
      w (r i).val = scaled φ (S h)) :
    Presentation P S q w (a ∪ c) := by
  have both (i) :
      Same ((P i).map slot slot) ((q (blocks dis l r i).val).map some some) ∧
      w (blocks dis l r i).val = scaled φ (S i) := by
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin j ≃ Fin (m+j)).surjective i
    cases i with
    | inl i => rw [blocks_left]; exact left i
    | inr i => rw [blocks_right]; exact right i
  refine ⟨blocks dis l r,slot,inj,fun i => (both i).1,?_,?_⟩
  · intro i j h
    rw [(both i).2,(both j).2]
    exact (Piece.move_strict φ).monotone (rational_strict.monotone h)
  · intro i
    rw [(both i).2] <;> rfl

def inRow (B : Finset V) (f : V → Fin (t+1)) (u : Fin n → V) : Vertex (t+1) n → Option V :=
  Sum.elim (fromBag B f) (some ∘ u)

theorem left_pair (B : Finset V) (f : V → Fin (t+1)) (u : Fin n → V) (v : Fin k → V)
    (p : Vertex (t+1) n × Vertex (t+1) n) :
    let d := decodeSlots B f u v
    let l : Vertex (t+1) n → RowJoin.V (t+1) n k :=
      fun x => RowJoin.embed (t+1) n k (x.map id Sum.inl)
    (p.map l l).map d d = p.map (inRow B f u) (inRow B f u) := by
  rcases p with ⟨x|x,y|y⟩ <;> simp [Prod.map,decodeSlots,privateSlots,inRow] <;> rfl

theorem right_pair (B : Finset V) (f : V → Fin (t+1)) (u : Fin n → V) (v : Fin k → V)
    (p : Vertex (t+1) k × Vertex (t+1) k) :
    let d := decodeSlots B f u v
    let r : Vertex (t+1) k → RowJoin.V (t+1) n k :=
      fun x => RowJoin.embed (t+1) n k (x.map id Sum.inr)
    (p.map r r).map d d = p.map (inRow B f v) (inRow B f v) := by
  rcases p with ⟨x|x,y|y⟩ <;> simp [Prod.map,decodeSlots,privateSlots,inRow] <;> rfl

end
end URMForestLift.Reduction.Numbering
#print axioms URMForestLift.Reduction.Numbering.left_pair
#print axioms URMForestLift.Reduction.Numbering.right_pair
