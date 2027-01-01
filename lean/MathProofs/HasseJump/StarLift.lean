import MathProofs.HasseJump.ForestLift

/-! # Lifting a deletion set to stars

Use the leaf characterization of forests. Distances are witnessed by walks
padded with equality steps, all of whose vertices survive deletion.
-/
namespace HasseJump
open Finset HasseTreedepth Relation PairGraph
variable {V : Type*}

/-- Each surviving vertex belongs to a star with a designated surviving centre.
Isolated vertices are their own centres. -/
structure StarDeletion (G : V → V → Prop) (A : Finset V) where
  center : V → V
  survives : ∀ x, x ∉ A → center x ∉ A
  fixed : ∀ x, x ∉ A → center (center x) = center x
  spoke : ∀ x, x ∉ A → x ≠ center x → G x (center x)
  edge : ∀ x y, x ∉ A → y ∉ A → G x y →
    center x = center y ∧ (x = center x ∨ y = center y)

def surviving (G : V → V → Prop) (A : Finset V) (x y : V) :=
  x ∉ A ∧ y ∉ A ∧ G x y

def FiveAfter (G : V → V → Prop) (A : Finset V) :=
  ∀ x y, x ∉ A → y ∉ A → ReflTransGen (surviving G A) x y →
    ∃ a b c d, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧ d ∉ A ∧
      (x = a ∨ G x a) ∧ (a = b ∨ G a b) ∧ (b = c ∨ G b c) ∧
      (c = d ∨ G c d) ∧ (d = y ∨ G d y)

variable {lt : V → V → Prop} {A : Finset V}

theorem PairGraph.private_step (x : V) (i j : Bool) :
    (x,i) = (x,j) ∨ lifted lt (x,i) (x,j) := by
  cases i <;> cases j <;> simp [copies_adj]

private theorem near_center (D : StarDeletion (HasseAdj lt) A) (x : Node V) (hx : x.1 ∉ A) :
    ∃ i j : Bool, (x = (x.1,i) ∨ lifted lt x (x.1,i)) ∧
      ((x.1,i) = (D.center x.1,j) ∨ lifted lt (x.1,i) (D.center x.1,j)) := by
  rcases x with ⟨x,b⟩
  by_cases e : x = D.center x
  · exact ⟨b,b,Or.inl rfl,Or.inl (congrArg (fun a => (a,b)) e)⟩
  rcases D.spoke x hx e with h | h
  · exact ⟨false,true,private_step x b _,Or.inr (copies_adj.mpr
      (Or.inl ⟨rfl,rfl,Or.inr h⟩))⟩
  · exact ⟨true,false,private_step x b _,Or.inr (copies_adj.mpr
      (Or.inr ⟨rfl,rfl,Or.inr h⟩))⟩

private theorem swap_step {x y : Node V} (h : x = y ∨ lifted lt x y) :
    y = x ∨ lifted lt y x := h.imp Eq.symm Or.symm

theorem StarDeletion.walk_center (D : StarDeletion (HasseAdj lt) A)
    {x y : Node V} (path : ReflTransGen (surviving (lifted lt) (A ×ˢ univ)) x y) :
    D.center x.1 = D.center y.1 := by
  induction path with
  | refl => rfl
  | @tail u v _ h ih =>
    apply ih.trans
    have step := D.edge u.1 v.1 (away.mp h.1) (away.mp h.2.1)
    rcases copies_adj.mp h.2.2 with ⟨_,_,e|c⟩ | ⟨_,_,e|c⟩
    · rw [e]
    · exact (step (Or.inl c)).1
    · rw [e]
    · exact (step (Or.inr c)).1

theorem five_lift (D : StarDeletion (HasseAdj lt) A) :
    FiveAfter (HasseAdj (LiftRel (Covers lt))) (A ×ˢ univ) := by
  intro x y hx hy path
  have e := D.walk_center path
  obtain ⟨i,j,h₁,h₂⟩ := near_center D x (away.mp hx)
  obtain ⟨k,l,h₅,h₄⟩ := near_center D y (away.mp hy)
  refine ⟨(x.1,i),(D.center x.1,j),(D.center y.1,l),(y.1,k),away.mpr ((away (x := x)).mp hx),
    away.mpr (D.survives _ (away.mp hx)),away.mpr (D.survives _ (away.mp hy)),
    away.mpr ((away (x := y)).mp hy),h₁,h₂,?_,swap_step h₄,swap_step h₅⟩
  rw [e]
  exact private_step _ _ _

/-- Every surviving set either contains a noncentral vertex with only
one possible neighbour, or consists entirely of centres. -/
theorem StarDeletion.forest {G : V → V → Prop} (D : StarDeletion G A) :
    ForestAfter G A := by
  intro s hs live
  by_cases h : ∃ x ∈ s, x ≠ D.center x
  · obtain ⟨x,hx,ne⟩ := h
    have only (y) (hy : y ∈ s) (e : G x y) : y = D.center x := by
      obtain ⟨eq,c⟩ := D.edge x y (live _ hx) (live _ hy) e
      exact (c.resolve_left ne).trans eq.symm
    exact ⟨x,hx,fun y hy z hz a b => (only y hy a).trans (only z hz b).symm⟩
  · have fixed (v) (hv : v ∈ s) : v = D.center v := by
      by_contra ne
      exact h ⟨v,hv,ne⟩
    obtain ⟨x,hx⟩ := hs
    have only (y) (hy : y ∈ s) (e : G x y) : D.center x = y :=
      (D.edge x y (live _ hx) (live _ hy) e).1.trans (fixed y hy).symm
    exact ⟨x,hx,fun y hy z hz a b => (only y hy a).symm.trans (only z hz b)⟩

theorem forest_lift [IsStrictOrder V lt] (D : StarDeletion (HasseAdj lt) A) :
    ForestAfter (HasseAdj (LiftRel (Covers lt))) (A ×ˢ univ) :=
  D.forest.lift

/-- Delete both copies of each supplied modulator vertex. -/
theorem star_modulator_lift [IsStrictOrder V lt] (D : StarDeletion (HasseAdj lt) A) :
    let B := A ×ˢ (univ : Finset Bool)
    B.card = 2 * A.card ∧ ForestAfter (HasseAdj (LiftRel (Covers lt))) B ∧
      FiveAfter (HasseAdj (LiftRel (Covers lt))) B := by
  exact ⟨by simp [card_product, Nat.mul_comm], forest_lift D, five_lift D⟩

end HasseJump
