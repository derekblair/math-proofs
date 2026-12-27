import MathProofs.HasseJump.AnnotationLayers
import MathProofs.HasseJump.AnnotationCuts

/-! # Reading vertices and closed sets from the finite state

A singleton is a nonempty mark without two distinct marked vertices.
The cut test quantifies over all marks, including the empty and full sets.
-/

namespace HasseJump.Clique.Verifier

variable {V K : Type} {F : Type → Type}

def point (g : Graph V K) (x : V) := g.mark (fun v => v = x)

def single (s : Base (K × Prop)) : Prop := s.1 Prod.snd ∧ ¬ s.2.1 Prod.snd

theorem single_iff (g : Graph V K) (p : V → Prop) :
    single (base (g.mark p)) ↔ ∃ x, p = fun v => v = x := by
  change (∃ x, p x) ∧ ¬ (∃ x y, x ≠ y ∧ p x ∧ p y) ↔ _
  constructor
  · rintro ⟨⟨x,hx⟩,unique⟩
    refine ⟨x,?_⟩
    funext v
    apply propext
    constructor
    · intro hv
      by_contra ne
      exact unique ⟨v,x,ne,hv,hx⟩
    · exact fun e => e.symm ▸ hx
  · rintro ⟨x,rfl⟩
    refine ⟨⟨x,rfl⟩,?_⟩
    rintro ⟨v,w,ne,hv,hw⟩
    exact ne (hv.trans hw.symm)

def allPoints (s : Layer (Layer F) K) (test : Layer F (K × Prop) → Prop) : Prop :=
  ∀ t ∈ s.2, single t.1 → test t

theorem allPoints_iff (a : Transitions F) (g : Graph V K)
    (test : Layer F (K × Prop) → Prop) :
    allPoints (a.layer.layer.view g) test ↔
      ∀ x, test (a.layer.view (point g x)) := by
  constructor
  · intro h x
    exact h _ ⟨fun v => v = x,rfl⟩ ((single_iff g _).mpr ⟨x,rfl⟩)
  · rintro h _ ⟨p,rfl⟩ hp
    obtain ⟨x,rfl⟩ := (single_iff g p).mp hp
    exact h x

/-- Forget the innermost set choice when a pair needs only one cut. -/
def oneCut (s : Layer (Layer Base) K) : Layer Base K :=
  (s.1,Prod.fst '' s.2)

theorem oneCut_view (g : Graph V K) :
    oneCut (tests.layer.layer.view g) = tests.layer.view g := by
  refine Prod.ext rfl ?_
  apply Set.ext
  intro u
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,⟨p,rfl⟩,rfl⟩

def same (s : Base K) (p q : K → Prop) : Prop :=
  s.1 (fun i => p i ∧ q i)

def here (s : Base (K × Prop)) (p : K → Prop) : Prop :=
  s.1 (fun i => p i.1 ∧ i.2)

def across (s : Base (K × Prop)) (rev : Bool) : Prop :=
  s.2.2 false Prod.snd (fun i => ¬ i.2) ∨
    (rev = true ∧ s.2.2 true (fun i => ¬ i.2) Prod.snd)

def reaches (s : Layer Base K) (rev : Bool) (p q : K → Prop) : Prop :=
  ∀ t ∈ s.2, here t p → ¬ across t rev → here t q

def precedes (s : Layer Base K) (p q : K → Prop) : Prop :=
  ¬ same s.1 p q ∧ reaches s false p q

/-- Predicates on the palette can name vertices once markers are present. -/
def Names (g : Graph V K) (p : K → Prop) (x : V) := ∀ v, p (g.color v) ↔ v = x

variable {g : Graph V K} {p q : K → Prop} {x y : V}

theorem same_iff (hx : Names g p x) (hy : Names g q y) :
    same (base g) p q ↔ x = y := by
  change (∃ v, p (g.color v) ∧ q (g.color v)) ↔ _
  constructor
  · rintro ⟨v,a,b⟩
    exact ((hx v).mp a).symm.trans ((hy v).mp b)
  · rintro rfl
    exact ⟨x,(hx x).mpr rfl,(hy x).mpr rfl⟩

theorem edge_iff (b : Bool) (hx : Names g p x) (hy : Names g q y) :
    (base g).2.2 b p q ↔ g.edge b x y := by
  change (∃ v w, g.edge b v w ∧ p (g.color v) ∧ q (g.color w)) ↔ _
  constructor
  · rintro ⟨v,w,e,hv,hw⟩
    rwa [← (hx v).mp hv,← (hy w).mp hw]
  · exact fun e => ⟨x,y,e,(hx x).mpr rfl,(hy y).mpr rfl⟩

theorem here_iff (U : V → Prop) (hx : Names g p x) :
    here (base (g.mark U)) p ↔ U x := by
  change (∃ v, p (g.color v) ∧ U v) ↔ _
  constructor
  · rintro ⟨v,hv,h⟩
    exact (hx v).mp hv ▸ h
  · exact fun h => ⟨x,(hx x).mpr rfl,h⟩

end HasseJump.Clique.Verifier
