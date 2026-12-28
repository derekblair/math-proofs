import MathProofs.HasseJump.BagTape

/-! # Computing summaries directly on postorder tapes

The Boolean records whether the stack has ever underflowed. Once a
pop fails, later leaves cannot repair the tape. The stack contents on
a successful prefix are the summaries of exactly the pending trees.
-/

namespace HasseJump.Frontier.BagTree

abbrev Stack (A : Type) := Bool × List A

variable {A : Type} (leaf : List ℕ → A) (node : List ℕ → A → A → A)

/-- The left summary is below the right summary on the stack. -/
def advance (d : A) (s : Stack A) (e : Bool × List ℕ) : Stack A :=
  bif s.1 then
    bif e.1 then (true,leaf e.2 :: s.2)
    else bif decide (2 ≤ s.2.length) then
      (true,node e.2 (s.2.getD 1 d) (s.2.getD 0 d) :: s.2.tail.tail)
    else (false,[])
  else (false,[])

def reduceTape (d : A) (w : Tape) : Stack A :=
  w.foldl (advance leaf node d) (true,[])

def singleRoot (s : Stack A) : Bool := s.1 && decide (s.2.length = 1)

def summarize : BagTree ℕ → A
  | .tip b => leaf b
  | .fork b l r => node b (summarize l) (summarize r)

private def projectStack : Option (List (BagTree ℕ)) → Stack A
  | none => (false,[])
  | some ts => (true,ts.map (summarize leaf node))

variable (d : A)

private theorem project_push (s : Option (List (BagTree ℕ))) (e : Bool × List ℕ) :
    advance leaf node d (projectStack leaf node s) e = projectStack leaf node (push s e) := by
  rcases e with ⟨tag,b⟩
  cases s with
  | none => cases tag <;> rfl
  | some ts =>
    cases tag with
    | true => rfl
    | false => rcases ts with _ | ⟨r,_ | ⟨l,ts⟩⟩ <;> rfl

private theorem project_fold (w : Tape) (s : Option (List (BagTree ℕ))) :
    w.foldl (advance leaf node d) (projectStack leaf node s) =
      projectStack leaf node (w.foldl push s) := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih => rw [List.foldl_cons,List.foldl_cons,project_push,ih]

theorem reduceTape_write {V : Type} (f : V → ℕ) (T : BagTree V) :
    reduceTape leaf node d (write f T) = (true,[summarize leaf node (number f T)]) := by
  have eq := project_fold leaf node d (write f T) (some [])
  rw [fold_write] at eq
  exact eq

private theorem project_single {s : Option (List (BagTree ℕ))}
    (h : singleRoot (projectStack leaf node s) = true) : ∃ T, s = some [T] := by
  rcases s with _ | ts
  · cases h
  rcases ts with _ | ⟨t,_ | ⟨u,ts⟩⟩
  · cases h
  · exact ⟨t,rfl⟩
  · simp [singleRoot,projectStack] at h

/-- This test is independent of the summary operations and the default. -/
theorem singleRoot_iff (w : Tape) :
    singleRoot (reduceTape leaf node d w) = true ↔ ∃ T, w = write id T := by
  constructor
  · intro h
    have eq : reduceTape leaf node d w = projectStack leaf node (w.foldl push (some [])) :=
      project_fold leaf node d w (some [])
    rw [eq] at h
    obtain ⟨T,ht⟩ := project_single leaf node h
    refine ⟨T,(read_iff w T).mp ?_⟩
    rw [read,ht] <;> rfl
  · rintro ⟨T,rfl⟩
    rw [reduceTape_write] <;> rfl

end HasseJump.Frontier.BagTree
