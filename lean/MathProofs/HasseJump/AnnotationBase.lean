import MathProofs.HasseJump.CliqueAnnotation

/-! # Colour tests for the annotation verifier

The two relations record original arcs (false) and selected arcs (true).
The base tests remember whether a colour predicate holds at one or at
two distinct vertices, and whether an arc joins two such predicates.
-/

namespace HasseJump.Clique.Verifier

variable {V W K L : Type}

structure Graph (V K : Type) where
  color : V → K
  edge : Bool → V → V → Prop

def Graph.join (g : Graph V K) (h : Graph W K) : Graph (V ⊕ W) K where
  color := Sum.elim g.color h.color
  edge b x y := match x, y with
    | .inl u, .inl v => g.edge b u v
    | .inr u, .inr v => h.edge b u v
    | _, _ => False

/-- Insert arcs according to the old colours, then change the palette. -/
def Graph.rewrite (g : Graph V K) (f : K → L) (r : Bool → K → K → Prop) : Graph V L where
  color x := f (g.color x)
  edge b x y := g.edge b x y ∨ r b (g.color x) (g.color y)

def Graph.mark (g : Graph V K) (p : V → Prop) : Graph V (K × Prop) where
  color x := (g.color x, p x)
  edge := g.edge

abbrev Base (K : Type) :=
  ((K → Prop) → Prop) × ((K → Prop) → Prop) × (Bool → (K → Prop) → (K → Prop) → Prop)

def base (g : Graph V K) : Base K :=
  (fun p => ∃ x, p (g.color x),
   fun p => ∃ x y, x ≠ y ∧ p (g.color x) ∧ p (g.color y),
   fun b p q => ∃ x y, g.edge b x y ∧ p (g.color x) ∧ q (g.color y))

def mergeBase (s t : Base K) : Base K :=
  (fun p => s.1 p ∨ t.1 p,
   fun p => s.2.1 p ∨ t.2.1 p ∨ (s.1 p ∧ t.1 p),
   fun b p q => s.2.2 b p q ∨ t.2.2 b p q)

/-- New arcs may include loops, so the two endpoint tests are independent. -/
def rewriteBase (f : K → L) (r : Bool → K → K → Prop) (s : Base K) : Base L :=
  (fun p => s.1 (p ∘ f),
   fun p => s.2.1 (p ∘ f),
   fun b p q => s.2.2 b (p ∘ f) (q ∘ f) ∨
     s.1 (fun i => p (f i) ∧ s.1 (fun j => q (f j) ∧ r b i j)))

theorem base_join (g : Graph V K) (h : Graph W K) :
    base (g.join h) = mergeBase (base g) (base h) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    apply propext
    constructor
    · rintro ⟨a,ha⟩
      rcases a with x | y
      · exact Or.inl ⟨x,ha⟩
      · exact Or.inr ⟨y,ha⟩
    · rintro (⟨x,hx⟩ | ⟨y,hy⟩)
      · exact ⟨Sum.inl x,hx⟩
      · exact ⟨Sum.inr y,hy⟩
  · funext p
    apply propext
    constructor
    · rintro ⟨a,b,ne,ha,hb⟩
      rcases a with x | x <;> rcases b with y | y
      · exact Or.inl ⟨x,y,fun e => ne (congrArg Sum.inl e),ha,hb⟩
      · exact Or.inr (Or.inr ⟨⟨x,ha⟩,⟨y,hb⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨y,hb⟩,⟨x,ha⟩⟩)
      · exact Or.inr (Or.inl ⟨x,y,fun e => ne (congrArg Sum.inr e),ha,hb⟩)
    · rintro (⟨x,y,ne,hx,hy⟩ | ⟨x,y,ne,hx,hy⟩ | ⟨⟨x,hx⟩,⟨y,hy⟩⟩)
      · exact ⟨Sum.inl x,Sum.inl y,fun e => ne (Sum.inl.inj e),hx,hy⟩
      · exact ⟨Sum.inr x,Sum.inr y,fun e => ne (Sum.inr.inj e),hx,hy⟩
      · exact ⟨Sum.inl x,Sum.inr y,by intro e; cases e,hx,hy⟩
  · funext b p q
    apply propext
    constructor
    · rintro ⟨a,c,e,ha,hc⟩
      rcases a with x | x <;> rcases c with y | y
      · exact Or.inl ⟨x,y,e,ha,hc⟩
      · exact False.elim e
      · exact False.elim e
      · exact Or.inr ⟨x,y,e,ha,hc⟩
    · rintro (⟨x,y,e,hx,hy⟩ | ⟨x,y,e,hx,hy⟩)
      · exact ⟨Sum.inl x,Sum.inl y,e,hx,hy⟩
      · exact ⟨Sum.inr x,Sum.inr y,e,hx,hy⟩

theorem base_rewrite (g : Graph V K) (f : K → L) (r : Bool → K → K → Prop) :
    base (g.rewrite f r) = rewriteBase f r (base g) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext b p q
  apply propext
  constructor
  · rintro ⟨x,y,e,hx,hy⟩
    rcases e with old | added
    · exact Or.inl ⟨x,y,old,hx,hy⟩
    · exact Or.inr ⟨x,hx,y,hy,added⟩
  · rintro (⟨x,y,e,hx,hy⟩ | ⟨x,hx,y,hy,e⟩)
    · exact ⟨x,y,Or.inl e,hx,hy⟩
    · exact ⟨x,y,Or.inr e,hx,hy⟩

end HasseJump.Clique.Verifier
