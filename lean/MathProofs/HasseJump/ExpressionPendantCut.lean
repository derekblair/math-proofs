import MathProofs.HasseJump.ExpressionPendantChoice
import MathProofs.HasseJump.ExpressionExteriorGuide

/-! # Cutting a term and checking the new fork

Keep the ambient type of names, including names outside the smaller
graph. This permits substitution without a renumbering step.
-/

namespace HasseJump.Clique.Search.Pendant
open Term Finset Exterior

variable {V K : Type} [DecidableEq V] [DecidableEq K]
  {d : Bool} {G : V → V → Prop} {f : Future K} {t l r : Term V K}

def without (S : Finset V) : Term V K → Term V K
  | .empty i => .empty i
  | .leaf x i => if x ∈ S then .empty i else .leaf x i
  | .fork a b => .fork (without S a) (without S b)
  | .paint i j a => .paint i j (without S a)
  | .link i j a => .link i j (without S a)

omit [DecidableEq K] in
theorem kept (S : Finset V) (t : Term V K) (x : V) :
    x ∈ (without S t).verts ↔ x ∈ t.verts ∧ x ∉ S := by
  induction t with
  | empty => simp [without,verts]
  | leaf y i => by_cases h : y ∈ S <;> by_cases e : x = y <;> simp [without,h,verts,e]
  | fork _ _ a b => simp only [without,verts,mem_union,a,b,or_and_right]
  | paint _ _ _ a | link _ _ _ a => exact a

theorem kept_color {S : Finset V} {x : V} (out : x ∉ S) (t : Term V K) :
    (without S t).color x = t.color x := by
  induction t with
  | empty => rfl
  | leaf y i => rw [without]; split <;> rfl
  | fork _ _ a b => simp only [without,color,kept,out,not_false_eq_true,and_true,a,b]
  | paint i j _ a => exact congrArg (recode i j) a
  | link _ _ _ a => exact a

theorem kept_edge {S : Finset V} {x y : V} (nx : x ∉ S) (ny : y ∉ S) (t : Term V K) :
    (without S t).edge d x y ↔ t.edge d x y := by
  induction t with
  | empty => rfl
  | leaf => rw [without]; split <;> rfl
  | fork _ _ a b => simp only [without,edge,kept,nx,ny,not_false_eq_true,and_true,a,b]
  | paint _ _ _ a => exact a
  | link _ _ _ a => simp only [without,edge,kept_color nx,kept_color ny,a]

omit [DecidableEq K] in
theorem kept_valid (S : Finset V) (v : t.Valid) : (without S t).Valid := by
  induction t with
  | empty => trivial
  | leaf => rw [without]; split <;> trivial
  | fork _ _ a b =>
    exact ⟨a v.1,b v.2.1,fun x m n => v.2.2 x ((kept _ _ _).mp m).1 ((kept _ _ _).mp n).1⟩
  | paint _ _ _ a => exact a v
  | link _ _ _ a => exact ⟨a v.1,v.2⟩

theorem kept_fits (S : Finset V) (h : Fits d G f t) : Fits d G f (without S t) := by
  refine ⟨kept_valid S h.valid,?_⟩
  intro x hx y hy
  obtain ⟨mx,nx⟩ := (kept _ _ _).mp hx
  obtain ⟨my,ny⟩ := (kept _ _ _).mp hy
  rw [kept_color nx,kept_color ny,kept_edge nx ny]
  exact h.arcs x mx y my

omit [DecidableEq K] in
theorem guided_subsets {D : Finset V → Prop} (small : ∀ s ⊆ t.verts, D s) :
    Guided D t := by
  induction t with
  | empty | leaf => exact small _ (Subset.refl _)
  | paint _ _ _ ih | link _ _ _ ih => exact ih small
  | fork _ _ a b =>
    exact ⟨small _ (Subset.refl _),a (fun s hs => small s fun _ m => mem_union_left _ (hs m)),
      b (fun s hs => small s fun _ m => mem_union_right _ (hs m))⟩

def Between (G : V → V → Prop) (f : Future K) (l r : Term V K) :=
  ∀ x ∈ l.verts, ∀ y ∈ r.verts,
    (G x y ↔ f (l.color x,r.color y) = true) ∧ (G y x ↔ f (r.color y,l.color x) = true)

theorem between (h : Fits d G f (fork l r)) : Between G f l r := by
  intro x hx y hy
  have no : y ∉ l.verts := fun m => h.valid.2.2 _ m hy
  have a := mem_union_left r.verts hx
  have b := mem_union_right l.verts hy
  simpa [edge,color,hx,no,h.valid.2.2 x hx] using And.intro (h.arcs x a y b) (h.arcs y b x a)

theorem combine (a : Fits d G f l) (b : Fits d G f r)
    (sep : ∀ x ∈ l.verts, x ∉ r.verts) (joins : Between G f l r) :
    Fits d G f (fork l r) := by
  have other (x) (m : x ∈ r.verts) : x ∉ l.verts := fun n => sep x n m
  refine ⟨⟨a.valid,b.valid,sep⟩,?_⟩
  intro x hx y hy
  rcases mem_union.mp hx with m|m <;> rcases mem_union.mp hy with n|n
  · simpa [edge,color,m,n,sep x m] using a.arcs x m y n
  · simpa [edge,color,m,other y n,sep x m] using (joins x m y n).1
  · simpa [edge,color,n,other x m,sep y n] using (joins y n x m).2
  · simpa [edge,color,other x m,other y n,m,n] using b.arcs x m y n

theorem flip_fits (h : Fits d G f (fork l r)) : Fits d G f (fork r l) :=
  combine h.right h.left (fun x a b => h.valid.2.2 x b a)
    (fun x a y b => (between h y b x a).symm)

theorem flip_color (ok : (fork l r).Valid) (x : V) (m : x ∈ (fork l r).verts) :
    (fork r l).color x = (fork l r).color x := by
  rcases mem_union.mp m with a|b
  · rw [color,color,if_neg (ok.2.2 x a),if_pos a]
  · rw [color,color,if_pos b,if_neg (fun n => ok.2.2 x n b)]

end HasseJump.Clique.Search.Pendant
