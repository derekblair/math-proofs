import MathProofs.HasseJump.BagProfileJoin

/-! # Finite enumeration of the join on one constant-boundary path -/

namespace HasseJump.Frontier.Profile

/-- At most one diagonal and two one-sided continuations per cell.
Fuel bounds even the paths with no simultaneous advances. -/
def generate : ℕ → List ℕ → List ℕ → List (List ℕ)
  | _, [], [] => [[]]
  | f+1, x :: xs, y :: ys =>
    (generate f xs ys ++ generate f xs (y :: ys) ++
      generate f (x :: xs) ys).map (List.cons (x+y))
  | _, _, _ => []

theorem mem_generate {a b s : List ℕ} {f : ℕ} (room : a.length + b.length ≤ f) :
    s ∈ generate f a b ↔ SumPath a b s := by
  induction f generalizing a b s with
  | zero =>
    cases a <;> cases b <;> simp only [List.length_nil,List.length_cons] at room
    · rw [generate,List.mem_singleton]
      exact ⟨fun e => e.symm ▸ SumPath.nil,fun h => by cases h; rfl⟩
    all_goals omega
  | succ f ih =>
    cases a with
    | nil =>
      cases b with
      | nil =>
        rw [generate,List.mem_singleton]
        exact ⟨fun e => e.symm ▸ SumPath.nil,fun h => by cases h; rfl⟩
      | cons y ys =>
        simp only [generate]
        exact ⟨fun h => False.elim (List.not_mem_nil h),fun h => nomatch h⟩
    | cons x xs =>
      cases b with
      | nil =>
        simp only [generate]
        exact ⟨fun h => False.elim (List.not_mem_nil h),fun h => nomatch h⟩
      | cons y ys =>
        simp only [List.length_cons] at room
        have one (t : List ℕ) : t ∈ generate f xs ys ↔ SumPath xs ys t :=
          ih (by omega)
        have two (t : List ℕ) : t ∈ generate f xs (y :: ys) ↔ SumPath xs (y :: ys) t :=
          ih (by simp only [List.length_cons]; omega)
        have three (t : List ℕ) : t ∈ generate f (x :: xs) ys ↔ SumPath (x :: xs) ys t :=
          ih (by simp only [List.length_cons]; omega)
        rw [generate,List.mem_map]
        simp only [List.mem_append,one,two,three]
        constructor
        · rintro ⟨u,p,rfl⟩
          rcases p with (h | h) | h
          · exact .step h
          · exact .left h
          · exact .right h
        · intro h
          cases h with
          | step p => exact ⟨_,.inl (.inl p),rfl⟩
          | left p => exact ⟨_,.inl (.inr p),rfl⟩
          | right p => exact ⟨_,.inr p,rfl⟩

def sums (k : ℕ) (a b : List ℕ) : List (List ℕ) :=
  (generate (a.length + b.length) a b).filter fun w => w.all fun x => decide (x ≤ k)

theorem mem_sums {k : ℕ} {a b s : List ℕ} :
    s ∈ sums k a b ↔ SumPath a b s ∧ ∀ x ∈ s, x ≤ k := by
  simp only [sums,List.mem_filter,mem_generate le_rfl,List.all_eq_true,decide_eq_true_eq]

theorem sums_replace {k : ℕ} {a b c d s : List ℕ}
    (h : Below a c) (i : Below b d) (g : s ∈ sums k c d) :
    ∃ t ∈ sums k a b, Below t s := by
  obtain ⟨p,r⟩ := mem_sums.mp g
  obtain ⟨t,q,u⟩ := SumPath.replaceBoth h i p
  exact ⟨t,mem_sums.mpr ⟨q,u.cap r⟩,u⟩

theorem sums_iff {k : ℕ} {a b c d : List ℕ} (h : Same a c) (i : Same b d) :
    (sums k a b).isEmpty = false ↔ (sums k c d).isEmpty = false := by
  have go {u v w z : List ℕ} (e : Below u w) (f : Below v z)
      (hs : (sums k w z).isEmpty = false) : (sums k u v).isEmpty = false := by
    obtain ⟨s,hs'⟩ : ∃ s, s ∈ sums k w z := by
      cases eq : sums k w z with
      | nil => simp [eq] at hs
      | cons x xs => exact ⟨x,List.mem_cons_self⟩
    obtain ⟨t,ht,_⟩ := sums_replace e f hs'
    cases eq : sums k u v with
    | nil => simp [eq] at ht
    | cons => rfl
  exact ⟨go h.2 i.2,go h.1 i.1⟩

end HasseJump.Frontier.Profile
