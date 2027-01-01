import MathProofs.HasseJump.ExpressionSwap

/-! # Restoring names after a local search

Only the third field of a leaf changes under an embedding of the vertex
set. Extending the palette by an initial segment preserves the entire
numerical tape.
-/

namespace HasseJump.Clique.Search.Parts
open Term Finset Slots.Syntax

variable {V W K : Type}

def move (f : V → W) : Term V K → Term W K
  | .empty i => .empty i
  | .leaf x i => .leaf (f x) i
  | .fork l r => .fork (move f l) (move f r)
  | .paint i j t => .paint i j (move f t)
  | .link i j t => .link i j (move f t)

section
variable [DecidableEq V] [DecidableEq W] {f : V → W} (hf : Function.Injective f)

theorem move_verts (f : V → W) (t : Term V K) :
    (move f t).verts = t.verts.image f := by
  induction t <;> simp_all only [move,verts,image_empty,image_singleton,image_union]

include hf

theorem move_mem (t : Term V K) (x : V) : f x ∈ (move f t).verts ↔ x ∈ t.verts := by
  rw [move_verts,mem_image]
  constructor
  · rintro ⟨y,hy,h⟩
    exact hf h ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

theorem move_valid {t : Term V K} (h : t.Valid) : (move f t).Valid := by
  induction t with
  | empty _ => trivial
  | leaf _ _ => trivial
  | fork l r il ir =>
    refine ⟨il h.1,ir h.2.1,fun z hz gz => ?_⟩
    rw [move_verts] at hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h.2.2 x hx ((move_mem hf r x).mp gz)
  | paint _ _ _ ih => exact ih h
  | link _ _ _ ih => exact ⟨ih h.1,h.2⟩

variable [DecidableEq K]

theorem move_color (t : Term V K) (x : V) : (move f t).color (f x) = t.color x := by
  induction t <;> simp_all only [move,color,move_mem hf]

theorem move_edge (d : Bool) (t : Term V K) (x y : V) :
    (move f t).edge d (f x) (f y) ↔ t.edge d x y := by
  induction t <;> simp_all only [move,edge,move_mem hf,move_color hf]

end

def redirect (xs : List ℕ) (op : OpCode) : OpCode :=
  bif decide (op.1 = 1) then (1,op.2.1,xs.getD op.2.2 0) else op

variable {m n k j : ℕ}

theorem redirect_eq (xs : List ℕ) (f : Fin m → Fin n)
    (eq : ∀ x, (f x).val = xs.getD x.val 0) (t : Term (Fin m) (Fin k)) :
    (named t).map (redirect xs) = named (move f t) := by
  unfold named
  induction t with
  | empty _ => rfl
  | leaf x i =>
    change [(1,i.val,xs.getD x.val 0)] = [(1,i.val,(f x).val)]
    rw [eq]
  | fork l r il ir => rw [encode,List.map_append,List.map_append,il,ir,move] <;> rfl
  | paint _ _ _ ih => rw [encode,List.map_append,ih,move] <;> rfl
  | link _ _ _ ih => rw [encode,List.map_append,ih,move] <;> rfl

theorem extend (le : k ≤ j) {t : Term (Fin n) (Fin k)} {d : Bool}
    {G : Fin n → Fin n → Prop} (p : t.Presents d G) :
    ∃ u : Term (Fin n) (Fin j), u.Presents d G ∧ named u = named t := by
  let c : Fin k → Fin j := fun x => ⟨x.val,x.isLt.trans_le le⟩
  have inj : Function.Injective c := fun _ _ h => Fin.ext (congrArg (@Fin.val j) h)
  refine ⟨Compiler.number c t,⟨Compiler.number_valid inj p.1,?_,?_⟩,?_⟩
  · rw [Compiler.number_verts]
    exact p.2.1
  · exact fun x y => (number_edge_iff inj d t x y).trans (p.2.2 x y)
  · unfold named
    rw [Compiler.encode_number] <;> rfl

end HasseJump.Clique.Search.Parts
