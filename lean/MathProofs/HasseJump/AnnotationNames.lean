import MathProofs.HasseJump.AnnotationScript

/-! # Naming the leaves of an annotated expression

The syntax fixes the order of the bits, including both matrices at every
fork. The name map is used only to compare the two graph semantics.
-/

namespace HasseJump.Clique.Verifier
open Term

variable {V K X Y : Type}

abbrev Panel (K : Type) := K → K → Bool

def request (p : Panel K) (i j : K) : Prop := p i j = true

def cells (ks : List K) (p : Panel K) : List Bool :=
  (ks ×ˢ ks).map fun ij => p ij.1 ij.2

variable [DecidableEq K]

/-- A parse on a fixed named term. Only the two leaf flags and the
two Boolean matrices at each fork are free choices. -/
inductive Spells (ks : List K) :
    Term V K → List Bool → (X : Type) → (X → V) → Script K X → Prop where
  | empty (i : K) : Spells ks (.empty i) [] Empty Empty.elim .empty
  | leaf (v : V) (i : K) (a b : Bool) :
      Spells ks (.leaf v i) [a,b] Unit (fun _ => v) (.leaf (i,a,b))
  | paint {t w X f s} (i j : K) : Spells ks t w X f s →
      Spells ks (.paint i j t) w X f (.unary (recode i j) (fun _ _ => False) s)
  | link {t w X f s} (i j : K) : Spells ks t w X f s →
      Spells ks (.link i j t) w X f (.unary id (rect true i j) s)
  | fork {l r u v X Y f h s z} (p q : Panel K) :
      Spells ks l u X f s → Spells ks r v Y h z →
      Spells ks (.fork l r) ((u ++ v) ++ (cells ks p ++ cells ks q))
        (X ⊕ Y) (Sum.elim f h) (.fork (request p) (request q) s z)

variable [DecidableEq V]

/-- The presentation arcs at this node need not yet include any of
the selected pairs. -/
structure Named (t : Term V K) (f : X → V) (g : Graph X (Ports K)) : Prop where
  inj : Function.Injective f
  mem : ∀ x, f x ∈ t.verts
  onto : ∀ v ∈ t.verts, ∃ x, f x = v
  label : ∀ x, (g.color x).1 = t.color (f x)
  arc : ∀ x y, g.edge false x y ↔ t.edge true (f x) (f y)

variable {t l r : Term V K} {f : X → V} {h : Y → V}
  {g : Graph X (Ports K)} {a : Graph Y (Ports K)}

theorem Named.fork (left : Named l f g) (right : Named r h a)
    (sep : ∀ x ∈ l.verts, x ∉ r.verts) (p q : K → K → Prop) :
    Named (.fork l r) (Sum.elim f h) (Graph.splice p q g a) := by
  have noL (y) : h y ∉ l.verts := fun e => sep _ e (right.mem y)
  have noR (x) := sep _ (left.mem x)
  constructor
  · rintro (x | x) (y | y) e
    · exact congrArg Sum.inl (left.inj e)
    · change f x = h y at e
      exact (noL y (e ▸ left.mem x)).elim
    · change h x = f y at e
      exact (noR y (e ▸ right.mem x)).elim
    · exact congrArg Sum.inr (right.inj e)
  · rintro (x | y)
    · exact Finset.mem_union_left _ (left.mem x)
    · exact Finset.mem_union_right _ (right.mem y)
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨x,rfl⟩ := left.onto v hv
      exact ⟨.inl x,rfl⟩
    · obtain ⟨y,rfl⟩ := right.onto v hv
      exact ⟨.inr y,rfl⟩
  · rintro (x | y)
    · change (g.color x).1 = (fork l r).color (f x)
      rw [color,if_pos (left.mem x),left.label]
    · change (a.color y).1 = (fork l r).color (h y)
      rw [color,if_neg (noL y),right.label]
  · rintro (x | x) (y | y) <;>
      simp [Graph.splice,Graph.tagged,Graph.join,Graph.rewrite,pairing,edge,
        left.mem,right.mem,noL,noR,left.arc,right.arc]

variable {ks : List K} {w : List Bool} {s : Script K X}

theorem Spells.named (parse : Spells ks t w X f s) (ok : t.Valid) :
    Named t f (Script.graph s) := by
  induction parse with
  | empty i =>
    exact ⟨fun ⦃x _⦄ _ => Empty.elim x,fun x => Empty.elim x,by simp [verts],
      fun x => Empty.elim x,fun x => Empty.elim x⟩
  | leaf v i a b =>
    exact ⟨by intro x y _; exact Subsingleton.elim x y,fun _ => Finset.mem_singleton_self _,
      fun _ hv => ⟨(),(Finset.mem_singleton.mp hv).symm⟩,fun _ => rfl,fun _ _ => Iff.rfl⟩
  | paint i j _ ih =>
    have n := ih ok
    refine ⟨n.inj,n.mem,n.onto,fun x => congrArg (recode i j) (n.label x),?_⟩
    intro x y
    simp only [Script.graph,Graph.rewrite,Script.add,and_false,or_false,edge,n.arc]
  | link i j _ ih =>
    have n := ih ok.1
    refine ⟨n.inj,n.mem,n.onto,n.label,?_⟩
    intro x y
    simp only [Script.graph,Graph.rewrite,Script.add,and_iff_right (rfl : false = false),
      edge,n.arc,n.label]
  | fork p q _ _ il ir =>
    exact (il ok.1).fork (ir ok.2.1) ok.2.2 (request p) (request q)

end HasseJump.Clique.Verifier
