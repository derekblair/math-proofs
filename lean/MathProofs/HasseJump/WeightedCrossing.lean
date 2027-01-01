import MathProofs.HasseJump.WeightedPorts

/-! # The two ordered rectangles at a union -/

namespace HasseJump.Clique.Verifier.Weighted
open Term Finset HasseTreedepth

variable {V K : Type}

def bill (w : V × V → ℕ) (A B : Finset V) (S : V → V → Bool) :=
  ∑ x ∈ A, ∑ y ∈ B, if S x y then w (x,y) else 0

theorem bill_congr (w : V × V → ℕ) {A B : Finset V} {S T : V → V → Bool}
    (eq : ∀ x ∈ A, ∀ y ∈ B, S x y = T x y) : bill w A B S = bill w A B T := by
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [eq x hx y hy]

theorem bill_univ [Fintype V] (w : V × V → ℕ) (S : V → V → Bool) :
    bill w univ univ S = selectionWeight w S := by
  simp only [selectionWeight,arcsOf,sum_filter,sum_product,bill]

variable [DecidableEq V]

theorem bill_union (w : V × V → ℕ) {A B : Finset V} (sep : Disjoint A B)
    (S : V → V → Bool) :
    bill w (A ∪ B) (A ∪ B) S =
      bill w A A S + bill w B B S + (bill w A B S + bill w B A S) := by
  simp only [bill,sum_union sep,sum_add_distrib]
  omega

variable [DecidableEq K]

def toll (w : V × V → ℕ) (l r : Term V K) (a b : Bank V K) (p q : Panel K) :=
  bill w l.verts r.verts (crossing l r a b p) +
  bill w r.verts l.verts (crossing r l b a q)

def keep (xs : List V) (l r : Term V K) (a b : Bank V K) (p q : Panel K) : Bank V K :=
  let f := crossing l r a b p
  let g := crossing r l b a q
  save xs (.fork l r) fun d => remaining l r a f g d ∪ remaining r l b g f d

variable [Fintype V] {xs : List V} {l r : Term V K} {S : V → V → Bool}
  {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt] {D : V → V → Prop}

theorem fork_eq (w : V × V → ℕ) (all : ∀ x, x ∈ xs) (ctx : (fork l r).Context true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) (ok : Feasible (coversB lt) S) :
    let a := bank xs l S
    let b := bank xs r S
    let p := panel l r S
    let q := panel r l S
    keep xs l r a b p q = bank xs (fork l r) S ∧
    bill w l.verts l.verts S + bill w r.verts r.verts S + toll w l r a b p q =
      bill w (fork l r).verts (fork l r).verts S := by
  let a := bank xs l S
  let b := bank xs r S
  let p := panel l r S
  let q := panel r l S
  have sep := ctx.valid.2.2
  have lr : ∀ x ∈ l.verts, ∀ y ∈ r.verts, crossing l r a b p x y = S x y :=
    fun _ hx _ hy => crossing_eq all ctx.left ctx.right sep reach ok hx hy
  have rl : ∀ y ∈ r.verts, ∀ x ∈ l.verts, crossing r l b a q y x = S y x :=
    fun _ hy _ hx => crossing_eq all ctx.right ctx.left (fun z hz h => sep z h hz) reach ok hy hx
  constructor
  · change save xs (fork l r) _ = save xs (fork l r) (ports (fork l r) S)
    apply congrArg (save xs (fork l r))
    funext d
    rw [remaining_eq (t := fork l r) (r := r) all ctx.left reach ok rfl lr rl d,
      remaining_eq (t := fork l r) (r := l) all ctx.right reach ok (union_comm _ _) rl lr d,
      ← union_inter_distrib_right]
    exact inter_eq_right.mpr fun _ h => (mem_filter.mp h).1
  · change _ + toll w l r a b p q = _
    rw [toll,bill_congr w lr,bill_congr w rl,verts,
      bill_union w (disjoint_left.mpr (fun x => sep x))]

end HasseJump.Clique.Verifier.Weighted
