import MathProofs.HasseJump.BagClockJoint

/-! # Load comparisons on constant-boundary paths

A comparison walks through the grid of two lists. At each visited
cell the first load is at most the second. One may stay on either
entry while advancing on the other. Both lists must finish.
-/

namespace HasseJump.Frontier.Profile

inductive Below : List ℕ → List ℕ → Prop
  | nil : Below [] []
  | step {x y xs ys} : x ≤ y → Below xs ys → Below (x :: xs) (y :: ys)
  | left {x y xs ys} : x ≤ y → Below xs (y :: ys) → Below (x :: xs) (y :: ys)
  | right {x y xs ys} : x ≤ y → Below (x :: xs) ys → Below (x :: xs) (y :: ys)

namespace Below

variable {a b c d : List ℕ}

theorem refl (a : List ℕ) : Below a a := by
  induction a with
  | nil => exact .nil
  | cons _ _ ih => exact .step le_rfl ih

theorem append (h : Below a b) (g : Below c d) : Below (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact g
  | step le _ ih => exact .step le ih
  | left le _ ih => exact .left le ih
  | right le _ ih => exact .right le ih

/-- Synchronize the repetitions of the middle word. -/
private def transAux : (a b c : List ℕ) → Below a b → Below b c → Below a c
  | [], [], [], .nil, .nil => .nil
  | [], [], _ :: _, .nil, g => nomatch g
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, g => nomatch g
  | x :: xs, y :: ys, z :: zs, .step e f, .step u v => .step (e.trans u) (transAux _ _ _ f v)
  | x :: xs, y :: ys, z :: zs, .step e f, .left u v => .left (e.trans u) (transAux _ _ _ f v)
  | x :: xs, y :: ys, z :: zs, .step e f, .right u v =>
      .right (e.trans u) (transAux _ _ _ (.step e f) v)
  | x :: xs, y :: ys, z :: zs, .left e f, .step u v => .left (e.trans u) (transAux _ _ _ f (.step u v))
  | x :: xs, y :: ys, z :: zs, .left e f, .left u v => .left (e.trans u) (transAux _ _ _ f (.left u v))
  | x :: xs, y :: ys, z :: zs, .left e f, .right u v => .step (e.trans u) (transAux _ _ _ f v)
  | x :: xs, y :: ys, z :: zs, .right e f, .step u v => .right (e.trans u) (transAux _ _ _ f v)
  | x :: xs, y :: ys, z :: zs, .right e f, .left u v => transAux _ _ _ f v
  | x :: xs, y :: ys, z :: zs, .right e f, .right u v =>
      .right (e.trans u) (transAux _ _ _ (.right e f) v)
termination_by a b c _ _ => a.length + b.length + c.length
decreasing_by all_goals simp only [List.length_cons] <;> omega

theorem trans {a b c : List ℕ} (h : Below a b) (g : Below b c) : Below a c :=
  transAux a b c h g

theorem shift (h : Below a b) (i : ℕ) :
    Below (a.map (· + i)) (b.map (· + i)) := by
  induction h with
  | nil => exact .nil
  | step le _ ih => exact .step (Nat.add_le_add_right le _) ih
  | left le _ ih => exact .left (Nat.add_le_add_right le _) ih
  | right le _ ih => exact .right (Nat.add_le_add_right le _) ih

theorem cap (h : Below a b) {k : ℕ} (ok : ∀ y ∈ b, y ≤ k) :
    ∀ x ∈ a, x ≤ k := by
  induction h with
  | nil => simp
  | step le _ ih =>
    obtain ⟨f,g⟩ := List.forall_mem_cons.mp ok
    exact List.forall_mem_cons.mpr ⟨le.trans f,ih g⟩
  | left le _ ih =>
    exact List.forall_mem_cons.mpr ⟨le.trans (List.forall_mem_cons.mp ok).1,ih ok⟩
  | right _ _ ih => exact ih (List.forall_mem_cons.mp ok).2

end Below

/-- The two comparisons may use different repetitions. -/
def Same (a b : List ℕ) : Prop := Below a b ∧ Below b a

namespace Same

variable {a b c : List ℕ}

theorem trans (h : Same a b) (g : Same b c) : Same a c :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

theorem context (h : Same a b) (s t : List ℕ) :
    Same (s ++ a ++ t) (s ++ b ++ t) :=
  ⟨((Below.refl s).append h.1).append (.refl t),
   ((Below.refl s).append h.2).append (.refl t)⟩

theorem repeat_two (x : ℕ) : Same [x,x] [x] :=
  ⟨.left le_rfl (.refl _),.right le_rfl (.refl _)⟩

private theorem low (x z : ℕ) (a : List ℕ) (e : x ≤ z) (h : ∀ y ∈ a, x ≤ y) :
    Below [x] (z :: a) := by
  induction a generalizing z with
  | nil => exact .step e .nil
  | cons y ys ih =>
    rw [List.forall_mem_cons] at h
    exact .right e (ih y h.1 h.2)

private theorem high (x z : ℕ) (a : List ℕ) (e : z ≤ x) (h : ∀ y ∈ a, y ≤ x) :
    Below (z :: a) [x] := by
  induction a generalizing z with
  | nil => exact .step e .nil
  | cons y ys ih =>
    rw [List.forall_mem_cons] at h
    exact .left e (ih y h.1 h.2)

/-- Shorten an interval whose endpoints bound every intermediate load. -/
theorem shortcut (x y : ℕ) (a : List ℕ)
    (h : (∀ z ∈ a, x ≤ z ∧ z ≤ y) ∨ (∀ z ∈ a, y ≤ z ∧ z ≤ x)) :
    Same (x :: (a ++ [y])) [x,y] := by
  cases a with
  | nil => exact ⟨.refl _,.refl _⟩
  | cons z zs =>
    rcases h with up | down
    · obtain ⟨e,f⟩ := List.forall_mem_cons.mp up
      refine ⟨.step le_rfl (high y z (zs ++ [y]) e.2 ?_),
        (low x x (z :: zs) le_rfl fun t ht => (up t ht).1).append (.refl [y])⟩
      intro t ht
      rcases List.mem_append.mp ht with m | m
      · exact (f t m).2
      · exact le_of_eq (List.mem_singleton.mp m)
    · obtain ⟨e,f⟩ := List.forall_mem_cons.mp down
      refine ⟨(high x x (z :: zs) le_rfl fun t ht => (down t ht).2).append (.refl [y]),
        .step le_rfl (low y z (zs ++ [y]) e.1 ?_)⟩
      intro t ht
      rcases List.mem_append.mp ht with m | m
      · exact (f t m).1
      · exact le_of_eq (List.mem_singleton.mp m).symm

end Same
end HasseJump.Frontier.Profile
