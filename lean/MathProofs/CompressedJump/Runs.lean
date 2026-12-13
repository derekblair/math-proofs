import MathProofs.CompressedJump.Interval
import MathProofs.CompressedJump.Power

/-! # Cuts and a bound on the number of constant runs -/

namespace CompressedJump
variable {α : Type*} [PartialOrder α] [DecidableLE α]

/-- An incoming edge contributes at most one. Hence every partial score is
attained at a prefix boundary. -/
theorem score_cut (p : Option α) (w : List α) (k : Nat) (h : k ≤ score p w) :
    ∃ u v, w = u ++ v ∧ score p u = k := by
  induction w generalizing p k with
  | nil => exact ⟨[], [], rfl, Nat.eq_zero_of_le_zero h |>.symm⟩
  | cons x xs ih =>
    by_cases hk : k = 0
    · exact ⟨[], x :: xs, rfl, hk.symm⟩
    rw [score_cons] at h
    have := edge_le p x
    obtain ⟨u,v,he,hs⟩ := ih (some x) (k - edge p x) (by omega)
    exact ⟨x :: u, v, by rw [he]; rfl, by rw [score_cons, hs]; omega⟩

variable [DecidableEq α]

/-- A change that costs no jump must exhaust its first type. In particular
a suffix of score t needs at most t plus the number of types many runs. -/
theorem run_bound {w : List α} (h : Legal w) :
    ∃ c : Code α, Narrow 1 c ∧ c.length ≤ jumps w + w.dedup.length ∧ decode c = w := by
  suffices aux : ∀ (u : List α) (a : α), Legal (a :: u) →
      ∃ (n : Nat) (c : Code α), Narrow 1 c ∧
        c.length + 1 ≤ jumps (a :: u) + (a :: u).dedup.length ∧
        copies [a] (n+1) ++ decode c = a :: u by
    cases w with
    | nil => exact ⟨[], by simp [Narrow], by simp, rfl⟩
    | cons a u =>
      obtain ⟨n,c,hn,hc,he⟩ := aux u a h
      exact ⟨([a],n+1) :: c, narrow_cons.mpr ⟨by simp, hn⟩, hc, he⟩
  intro u
  induction u with
  | nil =>
    intro a _
    exact ⟨0, [], by simp [Narrow], by simp, rfl⟩
  | cons b u ih =>
    intro a ha
    obtain ⟨n,c,hn,hc,he⟩ := ih b (legal_cons.mp ha).2
    by_cases eq : a = b
    · subst a
      refine ⟨n+1, c, hn, ?_, ?_⟩
      · rw [List.dedup_cons_of_mem (by simp)]
        simpa [jumps, edge] using hc
      · rw [copies_front [b] (n+1), List.append_assoc, he]; rfl
    · refine ⟨0, ([b],n+1) :: c, narrow_cons.mpr ⟨by simp, hn⟩, ?_, ?_⟩
      · simp only [List.length_cons, jumps, score_cons] at hc ⊢
        by_cases ab : a ≤ b
        · have out : a ∉ b :: u := by
            intro hm
            have ham := (List.mem_cons.mp hm).resolve_left eq
            exact (legal_cons.mp (legal_cons.mp ha).2).1 a ham (lt_of_le_of_ne ab eq)
          rw [List.dedup_cons_of_notMem out, List.length_cons]
          simp only [edge, ite_eq_left ab] at hc ⊢
          omega
        · have size : (b :: u).dedup.length ≤ (a :: b :: u).dedup.length := by
            apply (List.nodup_dedup _).length_le_of_subset
            intro x hx
            exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_dedup.mp hx))
          simp only [edge, ite_eq_right ab] at hc ⊢
          omega
      · rw [decode_cons, he]; rfl

omit [PartialOrder α] [DecidableLE α] in
theorem type_bound {u v : List α} (h : u ⊆ v) : u.dedup.length ≤ v.dedup.length :=
  (List.nodup_dedup _).length_le_of_subset fun _ hx =>
    List.mem_dedup.mpr (h (List.mem_dedup.mp hx))

end CompressedJump
