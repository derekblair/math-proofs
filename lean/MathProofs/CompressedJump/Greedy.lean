import MathProofs.CompressedJump.Priority

/-! # Literal greedy optimality from rank comparisons -/
namespace CompressedJump.Priority
variable {α : Type*} [PartialOrder α] [DecidableLE α]

/-- Among available labels, maximize the incoming jump first, then the rank. -/
def Greedy (r : α → Nat) : Option α → List α → Prop
  | _, [] => True
  | p, a :: s =>
    (∀ b, Available b (a :: s) →
      edge p b < edge p a ∨ (edge p b = edge p a ∧ r b ≤ r a)) ∧
    Greedy r (some a) s

theorem erase_cost [DecidableEq α] (a : α) (p : Option α) (s : List α) :
    score p s ≤ score p (s.erase a) + 2 := by
  induction s generalizing p with
  | nil => simp
  | cons x s ih =>
    by_cases eq : x = a
    · subst x
      rw [List.erase_cons_head]
      have ep := edge_le p a
      cases s with
      | nil => simp; omega
      | cons y s =>
        have ey := edge_le (some a) y
        simp only [score_cons]; omega
    · rw [List.erase_cons_tail (by simp [eq]), score_cons, score_cons]
      have := ih (some x)
      omega

/-- Literal optimality. Ranking is a structural hypothesis on the order
and the numerical priorities. No starting optimum is assumed. -/
theorem greedy_maximum (r : α → Nat) (p : Option α) (w : List α) (h : Legal w)
    (nd : w.Nodup) (hr : Ranking r w) (g : Greedy r p w)
    (v : List α) (hv : Legal v) (e : v.Perm w) : score p v ≤ score p w := by
  classical
  induction w generalizing p v with
  | nil => rw [e.eq_nil]
  | cons a w ih =>
    rw [Greedy] at g
    have next (s : List α) (hs : Legal s) (es : s.Perm w) :
        score (some a) s ≤ score (some a) w :=
      ih (some a) (legal_cons.mp h).2 (List.nodup_cons.mp nd).2
        (hr.tail h) g.2 s hs es
    cases v with
    | nil => simp at e
    | cons b s =>
      have av : Available a (b :: s) :=
        ⟨e.symm.subset (by simp),fun z hz => (available_head h).2 z (e.subset hz)⟩
      have bv : Available b (a :: w) :=
        ⟨e.subset (by simp),fun z hz => (available_head hv).2 z (e.symm.subset hz)⟩
      rcases g.1 b bv with better | ⟨tied, rank⟩
      · have ne : a ≠ b := by intro eq; subst a; omega
        have ab : ¬ a ≤ b := fun he => (available_head hv).2 a av.1 (lt_of_le_of_ne he ne)
        have ma := (List.mem_cons.mp av.1).resolve_left ne
        have es : (b :: s.erase a).Perm w :=
          ((List.Perm.swap b a _).trans (((List.perm_cons_erase ma).symm.cons b).trans e)).cons_inv
        have hs := hv.sub (List.Sublist.cons_cons b (List.erase_sublist (a := a)))
        have ns := next _ hs es
        have cost := erase_cost a (some b) s
        have jump : edge (some a) b = 1 := by simp [edge, ab]
        rw [score_cons, jump] at ns
        rw [score_cons, score_cons]
        omega
      · obtain ⟨u,hu,eu,su⟩ := yank r (b :: s) hv (e.nodup_iff.mpr nd) (hr.perm e)
          a av (by simpa using rank)
        have ns := next u (legal_cons.mp hu).2 (eu.trans e).cons_inv
        simp only [jumps, score_cons, show ∀ y : α, edge none y = 0 from fun _ => rfl] at su
        rw [score_cons, score_cons, tied]
        omega

end CompressedJump.Priority
