namespace Erdos151ExcessTwo

def allowed (a b : Bool) (s t : Bool) : Prop :=
  ¬ (s = a ∧ t = b)

theorem exists_bool_custom (P : Bool → Prop) : (∃ b, P b) ↔ P false ∨ P true := by
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

theorem compose_forbidden (a b c d s t : Bool) :
    (∃ u : Bool, allowed a b s u ∧ allowed c d u t) ↔
      (if b = c then True else allowed a d s t) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases s <;> cases t <;>
    simp [allowed]

theorem compose_free_left (c d t : Bool) :
    ∃ u : Bool, allowed c d u t := by
  exact ⟨!c, by cases c <;> simp [allowed]⟩

theorem theta_three (a₁ b₁ a₂ b₂ a₃ b₃ : Bool) :
    ∃ s t : Bool, allowed a₁ b₁ s t ∧ allowed a₂ b₂ s t ∧ allowed a₃ b₃ s t := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases b₃ <;>
    simp [allowed]

theorem unary_loop (a b s : Bool) :
    allowed a b s s ↔ (a ≠ b ∨ s ≠ a) := by
  cases a <;> cases b <;> cases s <;> simp [allowed]

def pathRel (s : Bool) (cs : List Bool) (t : Bool) : Prop :=
  match cs with
  | [] => s = t
  | c :: rest => ∃ u : Bool, allowed c c s u ∧ pathRel u rest t

inductive Reduction where
  | free
  | ban (a b : Bool)

def eval : Reduction → Bool → Bool → Prop
  | .free, _, _ => True
  | .ban a b, s, t => allowed a b s t

def reduce : Bool → List Bool → Reduction
  | c, [] => .ban c c
  | c, d :: ds =>
    match reduce d ds with
    | .free => .free
    | .ban a b => if c = a then .free else .ban c b

theorem reduce_exact (c : Bool) (cs : List Bool) (s t : Bool) :
    pathRel s (c :: cs) t ↔ eval (reduce c cs) s t := by
  induction cs generalizing c s t with
  | nil =>
    change (∃ u : Bool, allowed c c s u ∧ u = t) ↔ allowed c c s t
    constructor
    · rintro ⟨u, h, rfl⟩
      exact h
    · intro h
      exact ⟨t, h, rfl⟩
  | cons d ds ih =>
    change (∃ u : Bool, allowed c c s u ∧ pathRel u (d :: ds) t) ↔ _
    simp only [ih]
    cases h : reduce d ds with
    | free =>
      simp only [reduce, h, eval, and_true]
      exact ⟨fun _ => trivial, fun _ => ⟨!c, by cases c <;> simp [allowed]⟩⟩
    | ban a b =>
      by_cases hi : c = a <;> simpa [reduce, h, eval, hi] using compose_forbidden c c a b s t

def signedPathRel (s : Bool) (cs : List (Bool × Bool)) (t : Bool) : Prop :=
  match cs with
  | [] => s = t
  | (a,b) :: rest => ∃ u : Bool, allowed a b s u ∧ signedPathRel u rest t

def reduceSigned : Bool × Bool → List (Bool × Bool) → Reduction
  | (a,b), [] => .ban a b
  | (a,b), c :: cs =>
    match reduceSigned c cs with
    | .free => .free
    | .ban f t => if b = f then .free else .ban a t

theorem reduce_signed_exact (ab : Bool × Bool) (cs : List (Bool × Bool)) (s t : Bool) :
    signedPathRel s (ab :: cs) t ↔ eval (reduceSigned ab cs) s t := by
  induction cs generalizing ab s t with
  | nil =>
    rcases ab with ⟨a,b⟩
    change (∃ u : Bool, allowed a b s u ∧ u = t) ↔ allowed a b s t
    constructor
    · rintro ⟨u, h, rfl⟩
      exact h
    · intro h
      exact ⟨t, h, rfl⟩
  | cons d ds ih =>
    rcases ab with ⟨a,b⟩
    change (∃ u : Bool, allowed a b s u ∧ signedPathRel u (d :: ds) t) ↔ _
    simp only [ih]
    cases h : reduceSigned d ds with
    | free =>
      simp only [reduceSigned, h, eval, and_true]
      exact ⟨fun _ => trivial, fun _ => ⟨!b, by cases b <;> simp [allowed]⟩⟩
    | ban f p =>
      by_cases hi : b = f <;> simpa [reduceSigned, h, eval, hi] using compose_forbidden a b f p s t

theorem signed_cycle_sat (ab : Bool × Bool) (cs : List (Bool × Bool)) :
    ∃ s : Bool, signedPathRel s (ab :: cs) s := by
  cases h : reduceSigned ab cs with
  | free => exact ⟨false, (reduce_signed_exact ab cs false false).mpr (by simp [h, eval])⟩
  | ban a b =>
      refine ⟨!a, (reduce_signed_exact ab cs (!a) (!a)).mpr ?_⟩
      cases a <;> simp [h, eval, allowed]

#print axioms compose_forbidden
#print axioms theta_three
#print axioms unary_loop
#print axioms reduce_exact
#print axioms reduce_signed_exact
#print axioms signed_cycle_sat

end Erdos151ExcessTwo
