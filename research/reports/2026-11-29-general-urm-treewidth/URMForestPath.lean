import URMForestEarlier

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
variable {E V : Type} (p : E → V × V) (onBit : E → Bool)

def enabled (xs : List E) (e : E) := e ∈ xs ∧ onBit e = true

theorem path_nil (x y : V) : Path p (enabled onBit []) x y ↔ x = y := by
  constructor
  · intro h
    rcases h.cases_head with eq|⟨_,⟨e,he,_⟩,_⟩
    · exact eq
    · simp [enabled] at he
  · rintro rfl
    exact .refl

/-- A path can cross the new occurrence in either direction. The
previous graph need not be a forest and the list may contain repeats. -/
theorem path_cons (i : E) (xs : List E) (x y : V) :
    Path p (enabled onBit (i::xs)) x y ↔
      Path p (enabled onBit xs) x y ∨
      (onBit i = true ∧
        ((Path p (enabled onBit xs) x (p i).1 ∧ Path p (enabled onBit xs) (p i).2 y) ∨
         (Path p (enabled onBit xs) x (p i).2 ∧ Path p (enabled onBit xs) (p i).1 y))) := by
  have add : ∀ {u v}, Path p (enabled onBit xs) u v → Path p (enabled onBit (i::xs)) u v :=
    fun {_ _} => transport id (fun e he => direct e ⟨List.mem_cons_of_mem _ he.1,he.2⟩)
  constructor
  · intro h
    have sub (e : E) (he : enabled onBit (i::xs) e) : enabled onBit xs e ∨ e = i := by
      rcases List.mem_cons.mp he.1 with eq|mem
      · exact .inr eq
      · exact .inl ⟨mem,he.2⟩
    by_cases hit : onBit i = true
    · exact (oneMore p i sub h).imp_right (fun cross => ⟨hit,cross⟩)
    · left
      apply transport id _ h
      intro e he
      exact direct e ((sub e he).resolve_right (fun eq => hit (eq ▸ he.2)))
  · rintro (old|⟨hit,cross⟩)
    · exact add old
    · have d := direct (p := p) (s := enabled onBit (i::xs)) i ⟨List.mem_cons_self,hit⟩
      rcases cross with ⟨a,b⟩|⟨a,b⟩
      · exact (add a).trans (d.trans (add b))
      · exact (add a).trans ((reversePath d).trans (add b))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.path_nil
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.path_cons
