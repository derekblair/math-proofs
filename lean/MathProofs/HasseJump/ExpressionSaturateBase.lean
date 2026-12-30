import MathProofs.HasseJump.ExpressionSaturatePentagon

/-! # A fifteen-instruction base with a single exposed endpoint -/

namespace HasseJump.Clique.Search.Saturated.Pentagon
open HasseTreedepth Param Term
open Parts (move_verts move_valid move_color move_edge)

def arc (x y : ℕ) :=
  (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ y = 4) ∨ (2 ≤ x ∧ x+1 = y)

instance arcDecidable (x y : ℕ) : Decidable (arc x y) := by unfold arc; infer_instance

theorem edge_iff (n : ℕ) (x y : Fin (n+5)) :
    Covers (tail n).code.rel x y ↔ arc x.val y.val := by
  constructor
  · intro h
    have g := (rel n x y).mp h.1
    by_contra bad
    unfold arc at bad
    unfold less at g
    let z : Fin (n+5) := ⟨y.val-1,by omega⟩
    have val : z.val = y.val-1 := rfl
    exact h.2 z ((rel n x z).mpr (by unfold less; omega)) ((rel n z y).mpr (by unfold less; omega))
  · intro h
    unfold arc at h
    refine ⟨(rel n x y).mpr (by unfold less; omega),fun z l r => ?_⟩
    have a := (rel n x z).mp l
    have b := (rel n z y).mp r
    unfold less at a b
    omega

def base : Term (Fin 5) (Fin 3) :=
  let l : Term (Fin 5) (Fin 3) := link 2 0 (fork (leaf 0 2) (leaf 1 0))
  let r : Term (Fin 5) (Fin 3) := link 1 0 (fork (leaf 2 1) (leaf 3 0))
  let u := paint 1 2 (link 2 1 (fork l r))
  paint 2 0 (link 0 1 (fork u (leaf 4 1)))

private theorem base_valid : base.Valid := (legal_iff base).mp (by decide)

private theorem base_full : ∀ x : Fin 5, x ∈ base.verts := by decide

private theorem base_color :
    ∀ x : Fin 5, base.color x = if x.val+1 = 5 then 1 else 0 := by decide

private theorem base_graph :
    ∀ x y : Fin 5, base.edgeBit true x y = true ↔ arc x.val y.val := by decide

structure Segment {N : ℕ} (b : ℕ) (t : Term (Fin N) (Fin 3)) : Prop where
  valid : t.Valid
  mem : ∀ x, x ∈ t.verts ↔ x.val < b
  ink : ∀ x ∈ t.verts, t.color x = if x.val+1 = b then 1 else 0
  graph : ∀ x ∈ t.verts, ∀ y ∈ t.verts, t.edge true x y ↔ arc x.val y.val
  length : t.nodes + 10 = 5*b

theorem start_order {N : ℕ} (le : 5 ≤ N) : ∃ t : Term (Fin N) (Fin 3), Segment 5 t ∧
    Coded.leaves (Slots.Syntax.named t) = List.range 5 := by
  let f : Fin 5 → Fin N := fun x => ⟨x.val,x.isLt.trans_le le⟩
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (@Fin.val N) h)
  have lift (x) (h : x ∈ (Parts.move f base).verts) : ∃ a, f a = x := by
    rw [move_verts] at h
    obtain ⟨a,_,e⟩ := Finset.mem_image.mp h
    exact ⟨a,e⟩
  refine ⟨Parts.move f base,⟨move_valid inj base_valid,?_,?_,?_,?_⟩,by rfl⟩
  · intro x
    constructor
    · intro h
      obtain ⟨a,rfl⟩ := lift x h
      exact a.isLt
    · intro h
      rw [move_verts]
      exact Finset.mem_image.mpr ⟨⟨x.val,h⟩,base_full _,rfl⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := lift x hx
    exact (move_color inj base a).trans (base_color a)
  · intro x hx y hy
    obtain ⟨a,rfl⟩ := lift x hx
    obtain ⟨c,rfl⟩ := lift y hy
    exact (move_edge inj true base a c).trans ((edgeBit_iff base true a c).symm.trans (base_graph a c))
  · rfl

theorem start {N : ℕ} (le : 5 ≤ N) : ∃ t : Term (Fin N) (Fin 3), Segment 5 t := by
  obtain ⟨t,h,_⟩ := start_order le
  exact ⟨t,h⟩

end HasseJump.Clique.Search.Saturated.Pentagon
