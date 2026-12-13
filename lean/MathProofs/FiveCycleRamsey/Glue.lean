import MathProofs.FiveCycleRamsey.P4

namespace C5Radius
variable {V : Type*} (G : SimpleGraph V)

def Ball (r x : V) := x = r ∨ G.Adj r x ∨ LayerTwo G r x

def Proper (k : Nat) (r : V) (c : V → Nat) : Prop :=
  (∀ x, Ball G r x → c x < k) ∧
    ∀ x y, Ball G r x → Ball G r y → G.Adj x y → c x ≠ c y

def skip (a d : Nat) : Nat := if d < a then d else d + 1

theorem skip_bound {a d k : Nat} (h : d < k) : skip a d < k + 1 := by
  unfold skip
  split <;> omega

theorem skip_avoid (a d : Nat) : skip a d ≠ a := by
  unfold skip
  split <;> omega

theorem skip_inj (a : Nat) : Function.Injective (skip a) := by
  intro d e
  unfold skip
  split <;> split <;> omega

def Live (r x : V) : Prop := ∃ y, LayerTwo G r y ∧ G.Adj x y

noncomputable def join {r : V} (k : Nat) (c₁ : {x // G.Adj r x} → Nat)
    (c₂ : {x // LayerTwo G r x} → Nat) (x : V) : Nat := by
  classical
  exact if h₁ : G.Adj r x then c₁ ⟨x, h₁⟩
    else if h₂ : LayerTwo G r x then
      if Live G r x then
        skip (c₁ ⟨parent G h₂, (parent_spec G h₂).1⟩) (c₂ ⟨x, h₂⟩)
      else k
    else k

theorem join_proper (h : FiveFree G) {r : V} {k : Nat}
    (c₁ : {x // G.Adj r x} → Nat)
    (c₂ : {x // LayerTwo G r x} → Nat)
    (b₁ : ∀ a, c₁ a < k) (b₂ : ∀ b, c₂ b < k)
    (p₁ : ∀ a b, G.Adj a.val b.val → c₁ a ≠ c₁ b)
    (p₂ : ∀ a b, G.Adj a.val b.val → c₂ a ≠ c₂ b) :
    Proper G (k + 1) r (join G k c₁ c₂) := by
  classical
  constructor
  · intro x _
    unfold join
    split
    · have := b₁ ⟨x, ‹G.Adj r x›⟩
      omega
    · split
      · split
        · apply skip_bound
          exact b₂ _
        · omega
      · omega
  · suffices key : ∀ {x y}, G.Adj r x → Ball G r y →
        G.Adj x y → join G k c₁ c₂ x ≠ join G k c₁ c₂ y by
      intro x y hx hy e
      rcases hx with ex | ax | tx
      · subst x
        have z : G.Adj r y := e
        simp [join, z, LayerTwo, (ne_of_lt (b₁ ⟨y, z⟩)).symm]
      · exact key ax hy e
      rcases hy with ey | ay | ty
      · subst y
        exact (tx.2.1 e.symm).elim
      · exact (key ay (Or.inr (Or.inr tx)) e.symm).symm
      have X : Live G r x := ⟨y, ty, e⟩
      have Y : Live G r y := ⟨x, tx, e.symm⟩
      have P := parents_eq G h tx ty e
      simp only [join, tx.2.1, ty.2.1, tx, ty, dite_true, dite_false, X, Y, ite_true]
      have P' : (⟨parent G tx, (parent_spec G tx).1⟩ : {a // G.Adj r a}) =
          ⟨parent G ty, (parent_spec G ty).1⟩ := Subtype.ext P
      rw [P']
      exact fun eq => p₂ ⟨x, tx⟩ ⟨y, ty⟩ e (skip_inj _ eq)
    intro x y ax hy e
    rcases hy with ey | ay | ty
    · subst y
      simp [join, ax, LayerTwo, ne_of_lt (b₁ ⟨x, ax⟩)]
    · simp [join, ax, ay, p₁ ⟨x, ax⟩ ⟨y, ay⟩ e]
    by_cases live : Live G r y
    · obtain ⟨z, tz, yz⟩ := live
      have live : Live G r y := ⟨z, tz, yz⟩
      have P : x = parent G ty := unique_common_parent G h ty tz yz ax e
        (parent_spec G tz).1 (parent_spec G tz).2 |>.trans (parents_eq G h ty tz yz).symm
      have P' : (⟨x, ax⟩ : {a // G.Adj r a}) =
          ⟨parent G ty, (parent_spec G ty).1⟩ := Subtype.ext P
      simp only [join, ax, dite_true, ty.2.1, dite_false, ty, live, ite_true]
      rw [P']
      exact (skip_avoid _ _).symm
    · simp [join, ax, ty.2.1, ty, live, ne_of_lt (b₁ ⟨x, ax⟩)]

def K4Free : Prop :=
  ∀ u v w x : V, G.Adj u v → G.Adj u w → G.Adj u x →
    G.Adj v w → G.Adj v x → G.Adj w x → False

theorem first_no_tri (h : K4Free G) (r : V) (a : {x // G.Adj r x}) :
    ¬ Tri (G.induce {x | G.Adj r x}) a := by
  rintro ⟨b, c, ab, ac, bc⟩
  exact h r a b c a.property b.property c.property ab ac bc

theorem second_no_tri (h : K4Free G) (hf : FiveFree G) (r : V)
    (a : {x // LayerTwo G r x}) :
    ¬ Tri (G.induce {x | LayerTwo G r x}) a := by
  rintro ⟨b, c, ab, ac, bc⟩
  have P := parent_spec G a.property
  have eB := parents_eq G hf a.property b.property ab
  have eC := parents_eq G hf a.property c.property ac
  have pb : G.Adj (parent G a.property) b := eB.symm ▸ (parent_spec G b.property).2
  have pc : G.Adj (parent G a.property) c := eC.symm ▸ (parent_spec G c.property).2
  exact h (parent G a.property) a b c P.2 pb pc ab ac bc

theorem ball_four [LinearOrder V] (h : FiveFree G) (r : V) :
    ∃ c, Proper G 4 r c := by
  let A := G.induce {x | G.Adj r x}
  let B := G.induce {x | LayerTwo G r x}
  refine ⟨join G (r := r) 3 (colorP4 A) (colorP4 B), ?_⟩
  exact join_proper G h _ _ (colorP4_lt A) (colorP4_lt B)
    (fun a b ab => colorP4_proper A (first_noP4 G h r) ab)
    (fun a b ab => colorP4_proper B (second_noP4 G h r) ab)

theorem ball_three [LinearOrder V] (h : FiveFree G) (hk : K4Free G) (r : V) :
    ∃ c, Proper G 3 r c := by
  let A := G.induce {x | G.Adj r x}
  let B := G.induce {x | LayerTwo G r x}
  refine ⟨join G (r := r) 2 (colorP4 A) (colorP4 B), ?_⟩
  exact join_proper G h _ _ (colorP4_lt_two A (first_no_tri G hk r))
    (colorP4_lt_two B (second_no_tri G hk h r))
    (fun a b ab => colorP4_proper A (first_noP4 G h r) ab)
    (fun a b ab => colorP4_proper B (second_noP4 G h r) ab)

def TriangleFree : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj w u → False

theorem ball_two (h : FiveFree G) (ht : TriangleFree G) (r : V) :
    ∃ c, Proper G 2 r c := by
  classical
  refine ⟨(fun x => if G.Adj r x then 1 else 0), ?_, ?_⟩
  · intro x _
    change (if G.Adj r x then 1 else 0) < 2
    split <;> decide
  intro x y hx hy xy
  by_cases ax : G.Adj r x
  · have ay : ¬ G.Adj r y := fun ay => ht r x y ax xy ay.symm
    simp [ax, ay]
  by_cases ay : G.Adj r y
  · simp [ax, ay]
  have tx : LayerTwo G r x := by
    rcases hx with e | e | e
    · subst x
      exact (ay xy).elim
    · exact (ax e).elim
    · exact e
  have ty : LayerTwo G r y := by
    rcases hy with e | e | e
    · subst y
      exact (ax xy.symm).elim
    · exact (ay e).elim
    · exact e
  have E := parents_eq G h tx ty xy
  have px := (parent_spec G tx).2
  have py : G.Adj (parent G tx) y := E.symm ▸ (parent_spec G ty).2
  exact (ht (parent G tx) x y px xy py.symm).elim

end C5Radius
