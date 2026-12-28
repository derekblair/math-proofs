import MathProofs.HasseJump.AnnotationFlags

/-! # Recovering both matrices from the selected crossings -/

namespace HasseJump.Clique.Verifier
open Term HasseTreedepth

variable {V K X Y : Type} [DecidableEq V] [DecidableEq K] [Fintype V]

def panel (l r : Term V K) (S : V → V → Bool) : Panel K :=
  fun i j => paired l r (i,j) S

variable {l r : Term V K} {S : V → V → Bool} {f : X → V} {h : Y → V}
  {g : Graph X (Ports K)} {a : Graph Y (Ports K)}

private theorem panel_iff (left : Named l f g) (right : Named r h a)
    (p : Panel K) (A : Bool → X → Y → Prop)
    (read : ∀ x y, A true x y ↔ S (f x) (h y) = true) :
    (∀ i j, request p i j ↔ ∃ z, Fills g a A i j z) ↔ p = panel l r S := by
  have eq (i j) : (∃ z, Fills g a A i j z) ↔ panel l r S i j = true := by
    rw [panel,paired,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨x,y⟩,hx,hy,e⟩
      exact ⟨f x,left.mem x,h y,right.mem y,(left.label x).symm.trans hx,
        (right.label y).symm.trans hy,(read x y).mp e⟩
    · rintro ⟨u,hu,v,hv,iu,jv,e⟩
      obtain ⟨x,rfl⟩ := left.onto u hu
      obtain ⟨y,rfl⟩ := right.onto v hv
      exact ⟨(x,y),(left.label x).trans iu,(right.label y).trans jv,(read x y).mpr e⟩
  constructor
  · intro recorded
    funext i j
    exact Bool.eq_iff_iff.mpr ((recorded i j).trans (eq i j))
  · rintro rfl i j
    exact (eq i j).symm

variable {p q : Panel K}

theorem recorded_iff (left : Named l f g) (right : Named r h a)
    (inside : Inside S (Sum.elim f h) (Graph.splice (request p) (request q) g a)) :
    Script.Recorded (request p) (request q) g a ↔ p = panel l r S ∧ q = panel r l S :=
  and_congr (panel_iff left right p _ (fun x y => inside (.inl x) (.inr y)))
    (panel_iff right left q _ (fun y x => inside (.inr y) (.inl x)))

omit [DecidableEq V] [Fintype V] [DecidableEq K] in
theorem inside_fork (p q : K → K → Prop) :
    Inside S (Sum.elim f h) (Graph.splice p q g a) ↔
      Inside S f g ∧ Inside S h a ∧
      (∀ x y, (Graph.splice p q g a).edge true (.inl x) (.inr y) ↔ S (f x) (h y) = true) ∧
      (∀ y x, (Graph.splice p q g a).edge true (.inr y) (.inl x) ↔ S (h y) (f x) = true) := by
  have ll (x y : X) :
      (Graph.splice p q g a).edge true (.inl x) (.inl y) ↔ g.edge true x y := by
    simp [Graph.splice,Graph.tagged,Graph.join,Graph.rewrite,pairing]
  have rr (x y : Y) :
      (Graph.splice p q g a).edge true (.inr x) (.inr y) ↔ a.edge true x y := by
    simp [Graph.splice,Graph.tagged,Graph.join,Graph.rewrite,pairing]
  constructor
  · intro d
    exact ⟨fun x y => (ll x y).symm.trans (d (.inl x) (.inl y)),
      fun x y => (rr x y).symm.trans (d (.inr x) (.inr y)),
      fun x y => d (.inl x) (.inr y),fun y x => d (.inr y) (.inl x)⟩
  · rintro ⟨dl,dr,lr,rl⟩ (x | x) (y | y)
    · exact (ll x y).trans (dl x y)
    · exact lr x y
    · exact rl x y
    · exact (rr x y).trans (dr x y)

theorem join_inside {D : V → V → Prop} {lt : V → V → Prop}
    [DecidableRel lt] [IsStrictOrder V lt] (ctx : (fork l r).Context true D)
    (lo : ∀ x y, Covers lt x y → D x y) (hi : ∀ x y, D x y → lt x y)
    (ok : Feasible (coversB lt) S) (left : Named l f g) (right : Named r h a)
    (il : Inside S f g) (ir : Inside S h a) (bl : Boundary S l f g) (br : Boundary S r h a) :
    Inside S (Sum.elim f h)
      (Graph.splice (request (panel l r S)) (request (panel r l S)) g a) := by
  have sep := ctx.valid.2.2
  apply (inside_fork _ _).mpr
  refine ⟨il,ir,?_,?_⟩
  · intro x y
    have e := read_cross ctx.left.outside ctx.right.outside lo hi sep ok (left.mem x) (right.mem y)
    rw [splice_right,and_iff_right (rfl : true = true),left.label,right.label,e]
    exact and_congr (bl true x) (and_congr (br false y) Iff.rfl)
  · intro y x
    have e := read_cross ctx.right.outside ctx.left.outside lo hi (fun z hz h' => sep z h' hz)
      ok (right.mem y) (left.mem x)
    rw [splice_left,and_iff_right (rfl : true = true),left.label,right.label,e]
    exact and_congr (br true y) (and_congr (bl false x) Iff.rfl)

end HasseJump.Clique.Verifier
