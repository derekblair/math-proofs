import MathProofs.DyadicRank.MomentKeyTuples

/-! Store only the partner set and a vector of IDs with a reference
to the level table. A leaf checks this stack on its single candidate.
There is no vertex-indexed mask in a recursive call. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset MomentShore MomentLevel
open Route (Input)
variable {n : ℕ} {I : Type} [DecidableEq I]
variable {D : Book n} {N : Input n} {s t : Finset (Fin n)}

structure Frame (n : ℕ) (I : Type) where
  book : Book n
  other : Finset I
  code : I → Key n

def test (E : I → I → Prop) : List (Frame n I) → I → Fin n → Prop
  | [], _, _ => True
  | f::fs, i, x =>
    test E fs i x ∧
    (if f.other = ∅ then none else f.book.key x) = f.code i ∧
    ∀ j ∈ f.other, E j i → f.book.hit (f.code j) x = true

theorem push {M : I → Fin n → Prop} {fs : List (Frame n I)} {E : I → I → Prop}
    (h : EqualOn s (test E fs) M) (hl : Local N D s t) (hu : D.Unique)
    (C : Finset I) (u : I → Key n) (hv : ∀ i, D.Valid (u i)) :
    EqualOn s (test E (⟨D,C,u⟩::fs)) (child N E M t C (fun i => D.read (u i))) := by
  intro i x hx
  let a := if C = ∅ then none else D.key x
  have va : D.Valid a := by
    unfold a
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨x,rfl⟩
  have ha : D.read a = tint N t C x := by
    unfold a tint
    split
    · exact D.blank
    · exact hl x hx
  have he : a = u i ↔ tint N t C x = D.read (u i) := by
    rw [← ha]
    exact ⟨congrArg D.read,hu a va _ (hv i)⟩
  simp only [test,child,h i x hx,D.mem]
  exact and_congr Iff.rfl (and_congr he Iff.rfl)

theorem no_loops (p : ℕ) (i : Sieve.Pinned.Role p) : ¬need p i i := by
  rcases i with b|j <;> simp [need]

theorem end_test {M M' : I → Fin n → Prop} (h : EqualOn s M M')
    (E : I → I → Prop) (he : ∀ i, ¬E i i) (A : Finset I) :
    tip (fun _ => []) E s A M = tip N E s A M' := by
  have ht (i : I) : eligibleAt (fun _ => []) E s M i = eligibleAt N E s M' i := by
    ext x
    by_cases hx : x ∈ s
    · simp [eligibleAt,hx,he i,h i x hx]
    · simp [eligibleAt,hx]
  simp only [tip,ht]

end DyadicRank.MomentKey
