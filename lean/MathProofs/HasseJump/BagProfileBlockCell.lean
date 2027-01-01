import MathProofs.HasseJump.BagProfileBlock

/-! # One cell of a grid for reconstruction

A state has two real paths and the word to be dominated. All three
coordinates may advance independently. When only the target advances
the next witness already starts at the current pair of real positions,
so we must not emit a second copy.
-/

namespace HasseJump.Frontier.Profile.Block

variable {α β : Type}

def Fits (a b s : List ℕ) : Prop := ∃ t, SumPath a b t ∧ Below t s

theorem Fits.cases {a b s : List ℕ} {x y z : ℕ}
    (h : Fits (x :: a) (y :: b) (z :: s)) :
    x + y ≤ z ∧
    ((Fits a b s ∨ Fits a b (z :: s)) ∨
      ((Fits a (y :: b) s ∨ Fits a (y :: b) (z :: s)) ∨
        ((Fits (x :: a) b s ∨ Fits (x :: a) b (z :: s)) ∨ Fits (x :: a) (y :: b) s))) := by
  obtain ⟨t,p,le⟩ := h
  cases p with
  | step q =>
    cases le with
    | step e r => exact ⟨e,.inl (.inl ⟨_,q,r⟩)⟩
    | left e r => exact ⟨e,.inl (.inr ⟨_,q,r⟩)⟩
    | right e r => exact ⟨e,.inr (.inr (.inr ⟨_,.step q,r⟩))⟩
  | left q =>
    cases le with
    | step e r => exact ⟨e,.inr (.inl (.inl ⟨_,q,r⟩))⟩
    | left e r => exact ⟨e,.inr (.inl (.inr ⟨_,q,r⟩))⟩
    | right e r => exact ⟨e,.inr (.inr (.inr ⟨_,.left q,r⟩))⟩
  | right q =>
    cases le with
    | step e r => exact ⟨e,.inr (.inr (.inl (.inl ⟨_,q,r⟩)))⟩
    | left e r => exact ⟨e,.inr (.inr (.inl (.inr ⟨_,q,r⟩)))⟩
    | right e r => exact ⟨e,.inr (.inr (.inr ⟨_,.right q,r⟩))⟩

/-- A successful answer must carry the actual walk, including its order. -/
structure Valid (f : α → ℕ) (g : β → ℕ) (xs : List α) (ys : List β) (s : List ℕ)
    (ps : List (α × β)) : Prop where
  grid : Grid xs ys ps
  walk : SumPath (xs.map f) (ys.map g) (loads f g ps)
  below : Below (loads f g ps) s

def pick {γ : Type} : Option γ → Option γ → Option γ
  | some t, _ => some t
  | none, r => r

structure Choice {γ : Type} (P : Prop) (Q : γ → Prop) (r : Option γ) : Prop where
  sound : ∀ t, r = some t → Q t
  complete : P → ∃ t, r = some t

theorem Choice.pick {γ : Type} {P R : Prop} {Q : γ → Prop} {u v : Option γ}
    (l : Choice P Q u) (r : Choice R Q v) : Choice (P ∨ R) Q (Block.pick u v) := by
  cases u with
  | none =>
    refine ⟨r.sound,fun h => r.complete (h.resolve_left ?_)⟩
    intro p
    obtain ⟨_,e⟩ := l.complete p
    cases e
  | some t => exact ⟨l.sound,fun _ => ⟨t,rfl⟩⟩

theorem Choice.map {γ : Type} {P : Prop} {Q R : γ → Prop} {u : Option γ} (f : γ → γ)
    (h : Choice P Q u) (ok : ∀ t, Q t → R (f t)) : Choice P R (u.map f) := by
  constructor
  · intro t eq
    cases u with
    | none => cases eq
    | some x =>
      have e : f x = t := Option.some.inj eq
      exact e ▸ ok x (h.sound x rfl)
  intro p
  obtain ⟨x,e⟩ := h.complete p
  rw [e]
  exact ⟨f x,rfl⟩

abbrev Spec (f : α → ℕ) (g : β → ℕ) (xs : List α) (ys : List β) (s : List ℕ) :=
  Choice (Fits (xs.map f) (ys.map g) s) (Valid f g xs ys s)

variable {f : α → ℕ} {g : β → ℕ} {xs us : List α} {ys vs : List β} {s : List ℕ}
variable {x : α} {y : β} {z : ℕ}

private theorem prepend (e : f x + g y ≤ z)
    (grid : ∀ ps, Grid us vs ps → Grid (x :: xs) (y :: ys) ((x,y) :: ps))
    (path : ∀ t, SumPath (us.map f) (vs.map g) t →
      SumPath (f x :: xs.map f) (g y :: ys.map g) ((f x + g y) :: t))
    {u v : Option (List (α × β))}
    (a : Spec f g us vs s u) (b : Spec f g us vs (z :: s) v) :
    Choice (Fits (us.map f) (vs.map g) s ∨ Fits (us.map f) (vs.map g) (z :: s))
      (Valid f g (x :: xs) (y :: ys) (z :: s))
      (pick (u.map (List.cons (x,y))) (v.map (List.cons (x,y)))) := by
  apply Choice.pick
  · exact Choice.map _ a fun _ h => ⟨grid _ h.grid,path _ h.walk,.step e h.below⟩
  exact Choice.map _ b fun _ h => ⟨grid _ h.grid,path _ h.walk,.left e h.below⟩

private theorem stay {a b t : List ℕ} {i j : ℕ} (e : i + j ≤ z)
    (p : SumPath (i :: a) (j :: b) t) (le : Below t s) : Below t (z :: s) := by
  cases p <;> exact .right e le

abbrev Reader (α β : Type) := List α → List β → List ℕ → Option (List (α × β))

def cell (f : α → ℕ) (g : β → ℕ) (read : Reader α β) : Reader α β
  | [], [], [] => some []
  | x :: xs, y :: ys, z :: s =>
    if f x + g y ≤ z then
      let grow := fun us vs =>
        pick ((read us vs s).map (List.cons (x,y)))
          ((read us vs (z :: s)).map (List.cons (x,y)))
      pick (grow xs ys) (pick (grow xs (y :: ys))
        (pick (grow (x :: xs) ys) (read (x :: xs) (y :: ys) s)))
    else none
  | _, _, _ => none

theorem cell_cons {r : Reader α β}
    (d : Spec f g xs ys s (r xs ys s))
    (d' : Spec f g xs ys (z :: s) (r xs ys (z :: s)))
    (l : Spec f g xs (y :: ys) s (r xs (y :: ys) s))
    (l' : Spec f g xs (y :: ys) (z :: s) (r xs (y :: ys) (z :: s)))
    (b : Spec f g (x :: xs) ys s (r (x :: xs) ys s))
    (b' : Spec f g (x :: xs) ys (z :: s) (r (x :: xs) ys (z :: s)))
    (t : Spec f g (x :: xs) (y :: ys) s (r (x :: xs) (y :: ys) s)) :
    Spec f g (x :: xs) (y :: ys) (z :: s) (cell f g r (x :: xs) (y :: ys) (z :: s)) := by
  rw [cell]
  by_cases e : f x + g y ≤ z
  · rw [if_pos e]
    have diag := prepend (xs := xs) (ys := ys) (us := xs) (vs := ys) e (fun ps h =>
      ⟨.step h.first,.step h.second,by
        have := h.bound
        simp only [List.length_cons]
        omega⟩) (fun _ h => .step h) d d'
    have left := prepend (xs := xs) (ys := ys) (us := xs) (vs := y :: ys) e (fun ps h =>
      ⟨.step h.first,.more h.second,by
        have := h.bound
        simp only [List.length_cons] at this ⊢
        omega⟩) (fun _ h => .left h) l l'
    have right := prepend (xs := xs) (ys := ys) (us := x :: xs) (vs := ys) e (fun ps h =>
      ⟨.more h.first,.step h.second,by
        have := h.bound
        simp only [List.length_cons] at this ⊢
        omega⟩) (fun _ h => .right h) b b'
    have still : Choice (Fits ((x :: xs).map f) ((y :: ys).map g) s)
        (Valid f g (x :: xs) (y :: ys) (z :: s)) (r (x :: xs) (y :: ys) s) := by
      refine ⟨?_,t.complete⟩
      intro ps he
      have h := t.sound ps he
      exact ⟨h.grid,h.walk,stay e h.walk h.below⟩
    have combined := diag.pick (left.pick (right.pick still))
    refine ⟨combined.sound,?_⟩
    intro h
    exact combined.complete (Fits.cases h).2
  rw [if_neg e]
  exact ⟨fun _ h => (by cases h),fun h => False.elim (e (Fits.cases h).1)⟩

end HasseJump.Frontier.Profile.Block
