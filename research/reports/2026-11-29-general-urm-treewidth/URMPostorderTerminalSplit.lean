import Init

/-!
A two-color certificate for a balanced separator and a depth-first
enumerator for the three choices per terminal. Only a leaf calls
the test. The counter counts even the tests rejected by size alone.
-/
namespace URMSeparator.TerminalSearch

/-- The colors of deleted vertices (and of vertices outside U)
are immaterial. Every surviving edge has a single color. -/
structure Valid (adj : Nat → Nat → Bool) (U W : List Nat) (k : Nat)
    (D : List Nat) (p : Nat → Bool) : Prop where
  nodup : D.Nodup
  sub : D ⊆ U
  size : D.length ≤ k
  balance : ∀ b : Bool, (W.filter fun x => decide (x ∉ D) && (p x == b)).length ≤ 2*k
  agree : ∀ x ∈ U, ∀ y ∈ U, adj x y = true → x ∉ D → y ∉ D → p x = p y

/-- None means delete the terminal. -/
abbrev Mark := Nat → Option Bool

variable {α : Type}

private def assign (q : Mark) (x : Nat) (c : Option Bool) : Mark :=
  fun v => if v = x then c else q v

/-- Defer the next subtree until the previous one has failed. -/
private def next (r : Nat × Option α) (s : Unit → Nat × Option α) : Nat × Option α :=
  match r.2 with
  | some _ => r
  | none =>
    let t := s ()
    (r.1 + t.1, t.2)

def walk (test : Mark → Option α) : List Nat → Mark → Nat × Option α
  | [], q => (1, test q)
  | x :: xs, q =>
    next (walk test xs (assign q x (some true))) fun _ =>
      next (walk test xs (assign q x (some false))) fun _ =>
        walk test xs (assign q x none)

private theorem next_bound (r : Nat × Option α) (s : Unit → Nat × Option α) :
    (next r s).1 ≤ r.1 + (s ()).1 := by
  unfold next
  split <;> simp

private theorem next_some {r : Nat × Option α} {s : Unit → Nat × Option α} {z : α}
    (h : (next r s).2 = some z) : r.2 = some z ∨ (s ()).2 = some z := by
  unfold next at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

private theorem next_none {r : Nat × Option α} {s : Unit → Nat × Option α}
    (h : (next r s).2 = none) : r.2 = none ∧ (s ()).2 = none := by
  unfold next at h
  split at h
  · rename_i e
    simp [e] at h
  · exact ⟨by assumption, h⟩

variable {test : Mark → Option α} {W : List Nat} {q : Mark}

theorem walk_bound (test : Mark → Option α) (W : List Nat) (q : Mark) :
    (walk test W q).1 ≤ 3^W.length := by
  induction W generalizing q with
  | nil => simp [walk]
  | cons x xs ih =>
    rw [walk, List.length_cons, Nat.pow_succ]
    refine Nat.le_trans (next_bound _ _) ?_
    refine Nat.le_trans (Nat.add_le_add (ih _) (next_bound _ _)) ?_
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (ih _) (ih _)) _) ?_
    omega

theorem walk_found {z : α} (h : (walk test W q).2 = some z) :
    ∃ m, test m = some z := by
  induction W generalizing q with
  | nil => exact ⟨q,h⟩
  | cons x xs ih =>
    rw [walk] at h
    obtain h|h := next_some h
    · exact ih h
    obtain h|h := next_some h
    · exact ih h
    · exact ih h

/-- On failure even the prescribed assignment fails, provided it
agrees with the initial assignment outside the remaining terminals. -/
theorem walk_failed (h : (walk test W q).2 = none) (m : Mark)
    (e : ∀ v, v ∉ W → m v = q v) : test m = none := by
  induction W generalizing q with
  | nil =>
    have same : m = q := funext fun v => e v (by simp)
    rw [same]
    exact h
  | cons x xs ih =>
    rw [walk] at h
    obtain ⟨a,h⟩ := next_none h
    obtain ⟨b,c⟩ := next_none h
    have picked : (walk test xs (assign q x (m x))).2 = none := by
      cases m x with
      | none => exact c
      | some t =>
        cases t
        · exact b
        · exact a
    apply ih picked
    intro v hv
    by_cases ve : v = x
    · simp [assign,ve]
    · simpa [assign,ve] using e v (by simp [ve,hv])

end URMSeparator.TerminalSearch

#print axioms URMSeparator.TerminalSearch.walk_bound
#print axioms URMSeparator.TerminalSearch.walk_found
#print axioms URMSeparator.TerminalSearch.walk_failed
