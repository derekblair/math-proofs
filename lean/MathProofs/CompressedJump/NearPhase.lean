import MathProofs.CompressedJump.TiePhase

/-! # Charging the transition from a strict leader to a tie -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α] {s : Data α} {A B T U u v : List α}
    {x y z d : α} {f r : α → Int} {mode : Mode} {H : Int} {k n : Nat}

omit [DecidableEq α] in
theorem rebase (t : Top A f H T) (e : A.Perm B) {g : α → Int} (eq : ∀ a ∈ A, f a = g a) :
    Top B g H T := by
  refine ⟨t.nd,fun a => ?_,fun a m => ?_⟩
  · rw [t.mem,← e.mem_iff];exact and_congr_right fun m => by rw [eq a m]
  · rw [← eq _ (e.symm.subset m)];exact t.bound _ (e.symm.subset m)

omit [DecidableEq α] in
theorem dom_perm (dom : Dominates A f d) (e : A.Perm B) : Dominates B f d :=
  ⟨e.subset dom.1,fun a m => dom.2 a (e.symm.subset m)⟩

theorem Live.literals (l : Live s A r x (u ++ v) z) (exit : v = [] ∨
    ∃ H T, Top A (spend (value s r) u) H T ∧ 2 ≤ T.length) :
    Done s A r x .near (u ++ v) z (3*A.length+2+u.length) := by
  induction u generalizing x r with
  | nil =>
    rcases exit with rfl | ⟨H,T,t,m⟩
    · exact (l.empty _).mono (by omega)
    · have eq : spend (value s r) [] = value s r := by funext;simp [spend]
      rw [eq] at t
      exact l.from_tie t m (by decide)
  | cons a u ih =>
    obtain ⟨d,dom⟩ | ⟨H,T,t,m⟩ := split_peak l.nd (by have := l.size;omega) (value s r)
    · have exit' : v = [] ∨ ∃ H T, Top A (spend (value s (spend r [a])) u) H T ∧
          2 ≤ T.length := by
        rw [value_spend,← spend_append];exact exit
      exact l.literal (by rw [l.lead_step dom (by decide)];simp [leadMove]) (ih l.tail exit')
    · exact (l.from_tie t m (by decide)).mono (by omega)

theorem Live.near (l : Live s A r x u z) (dom : Dominates A (value s r) d) (free : x ≠ d)
    (e : A.Perm (d :: B)) (t : Top B (value s r) H T) (ne : 0 < T.length)
    (near : Near d (value s r) r H T) : Done s A r x .near u z (5*A.length+2) := by
  have p := l.reindex e
  obtain ⟨a,b,rfl,short,exit⟩ := dominant_short p.nd (dom_perm dom e) (by simp [free])
    t ne near p.left p.path
  have size := t.nd.length_le_of_subset t.sub
  have len := e.length_eq
  rw [List.length_cons] at len
  apply Done.mono (l.literals ?_) (by omega)
  rcases exit with h | ⟨H,T,h,m,_⟩
  · exact .inl h
  · exact .inr ⟨H,T,rebase h e.symm (fun _ _ => rfl),m⟩

theorem erase_leader (d : α) (m : d ∈ A) (nd : A.Nodup) (size : 2 ≤ A.length) :
    A.Perm (d :: A.erase d) ∧ d ∉ A.erase d ∧ (A.erase d).Nodup ∧ 0 < (A.erase d).length := by
  have e := List.perm_cons_erase m
  have len := e.length_eq
  rw [List.length_cons] at len
  exact ⟨e,nd.not_mem_erase,nd.erase _,by omega⟩

theorem Live.near_start (l : Live s A r x u z) (dom : Dominates A (value s r) d) (free : x ≠ d)
    (t : Top (A.erase d) (value s r) H T) (ne : 0 < T.length)
    (near : Near d (value s r) r H T) : Done s A r x .fast u z (5*A.length+2) := by
  have e := (erase_leader d dom.1 l.nd l.size).1
  have done := l.near dom free e t ne near
  have pos := fun a (m : a ∈ A.erase d) => l.pos a (List.mem_of_mem_erase m)
  have zero : pairedRounds s.N (A.erase d) r (value s r) H d T.length = 0 := by
    by_contra nz
    obtain ⟨le,st,lead⟩ := (paired_iff t ne pos (l.pos _ dom.1)).mp (Nat.one_le_iff_ne_zero.mpr nz)
    have gap := lead 0 (by decide)
    simp at gap st
    rcases near with ⟨a,m,h⟩ | bound | bound
    · have := ((rounds_iff t pos).mp le).2.1 a m;omega
    · omega
    · omega
  have len := (same_group (group_top pos (l.nd.erase _) t) t).length_eq
  cases u with
  | nil => exact (l.empty _).mono (by omega)
  | cons a u =>
    rintro (_ | fuel) le
    · omega
    have h := done (fuel+1) le
    have same : step s A r x a .fast = step s A r x a .near := by
      rw [l.lead_step dom (by decide),l.lead_step dom (by decide)]
      simp [leadMove,free,high_eq pos t ne,len,zero]
    rw [l.unroll,same,← l.unroll]
    exact h

end CompressedJump.Scheduler.Fast
