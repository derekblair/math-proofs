import MathProofs.CompressedJump.PhaseState

/-! # Whole powers preserve the literal trajectory -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α] {s : Data α} {A B T U u v : List α}
    {x y z d : α} {f r : α → Int} {mode : Mode} {H : Int} {k n : Nat}

theorem Live.path (l : Live s A r x u z) :
    Walk s.key.tie true A (some x) (value s r) u := by
  induction u generalizing x r with
  | nil => trivial
  | cons y u ih =>
    rw [Walk];exact ⟨l.pick,by rw [← value_spend];exact ih l.tail⟩

theorem value_shift (s : Data α) (r : α → Int) (u : List α) (k : Nat) :
    value s (shift r u k) = shift (value s r) u k := by
  funext a; simp only [value,heightsAt,shift];omega

theorem Live.fire (l : Live s A r x u z) (ne : 0 < T.length) (pk : 0 < k)
    (walk : Walk s.key.tie true A (some x) (value s r) (copies T k))
    (safe : Leaves A r (copies T k))
    (choose : ∀ a, step s A r x a mode = ⟨T,k,.fast⟩) :
    ∃ v y, last (some x) T = some y ∧ Live s A (shift r T k) y v z ∧
      ∀ n, Done s A (shift r T k) y .fast v z n → Done s A r x mode u z (n+1) := by
  have pos := Nat.mul_pos pk ne
  have pw : 0 < (copies T k).length := by rwa [copies_length]
  obtain ⟨v,y,e,h,t⟩ := l.peel (List.ne_nil_of_length_pos pw) walk safe
  rw [spend_copies] at t
  have lastT : last (some x) T = some y := by
    cases k with
    | zero => omega
    | succ n => rwa [last_copies] at h
  refine ⟨v,y,lastT,t,?_⟩
  intro n next
  cases u with
  | nil => have := congrArg List.length e;simp only [List.length_append,List.length_nil] at this;omega
  | cons a u =>
    rintro (_ | fuel) le
    · omega
    rw [l.unroll,choose]
    simp only [Move.pay,Move.exit,debitBase_eq,lastT,Option.getD_some]
    rw [next fuel (by omega),e,List.append_assoc]

omit [DecidableEq α] in
theorem top_perm (t : Top A f H T) (e : U.Perm T) : Top A f H U :=
  ⟨e.nodup_iff.mpr t.nd,fun _ => e.mem_iff.trans (t.mem _),t.bound⟩

theorem Live.tied_step (l : Live s A r x u z) (t : Top A (value s r) H T)
    (many : 2 ≤ T.length) (run : mode ≠ .tail) (a : α) :
    step s A r x a mode = tieMove x a (group s A r H) (rounds s.N A r (value s r) H) := by
  have len := (same_group t (group_top l.pos l.nd t)).length_eq
  simp only [step,ite_eq_right run,high_eq l.pos t (by omega)]
  split
  · next b e => rw [e] at len;simp at len;omega
  · rfl

omit [DecidableEq α] in
theorem dom_top (dom : Dominates A f d) : Top A f (f d) [d] := by
  refine ⟨by simp,fun a => ?_,fun a m => ?_⟩
  · rw [List.mem_singleton]
    exact ⟨by rintro rfl;exact ⟨dom.1,rfl⟩,fun ⟨m,e⟩ => by
      by_contra ne;exact (dom.2 a m ne).ne e⟩
  · by_cases h : a = d
    · exact le_of_eq (congrArg f h)
    · exact (dom.2 a m h).le

theorem Live.lead_step (l : Live s A r x u z) (dom : Dominates A (value s r) d)
    (run : mode ≠ .tail) (a : α) : step s A r x a mode = leadMove s A r x a mode d := by
  have t := dom_top dom
  have e := List.perm_singleton.mp (same_group (group_top l.pos l.nd t) t)
  simp only [step,ite_eq_right run,high_eq l.pos t (by simp),e]

omit [DecidableEq α] in
theorem split_peak (nd : A.Nodup) (ne : 0 < A.length) (f : α → Int) :
    (∃ d, Dominates A f d) ∨ ∃ H T, Top A f H T ∧ 2 ≤ T.length := by
  obtain ⟨H,T,t,length⟩ := peak nd (List.ne_nil_of_length_pos ne) f
  by_cases many : 2 ≤ T.length
  · exact .inr ⟨H,T,t,many⟩
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show T.length = 1 by omega)
  obtain ⟨m,e⟩ := (t.mem a).mp (by simp)
  refine .inl ⟨a,m,fun b mb h => ?_⟩
  rw [e];exact lt_of_le_of_ne (t.bound _ mb) fun eq =>
    h (List.mem_singleton.mp ((t.mem _).mpr ⟨mb,eq⟩))

theorem advance (t : Top A f H T) (nd : A.Nodup)
    (low : ∀ a ∈ A, a ∉ T → f a ≤ H-k) :
    (∃ U, Top A (shift f T k) (H-k) U ∧ T.length < U.length) ∨
    (Top A (shift f T k) (H-k) T ∧ ¬ ∃ a ∈ A, a ∉ T ∧ f a = H-k) := by
  by_cases hit : ∃ a ∈ A, a ∉ T ∧ f a = H-k
  · obtain ⟨U,a,_,b⟩ := growth t hit nd low
    exact .inl ⟨U,a,b⟩
  have eq (a) (m : a ∈ T) : shift f T k a = H-k := by
    simp [shift,t.nd.count_of_mem m,((t.mem _).mp m).2]
  refine .inr ⟨⟨t.nd,fun a => ⟨fun m => ⟨t.sub m,eq a m⟩,?_⟩,fun a ma => ?_⟩,hit⟩
  · rintro ⟨ma,h⟩
    by_contra out
    exact hit ⟨a,ma,out,by simpa [shift,List.count_eq_zero.mpr out] using h⟩
  · by_cases m : a ∈ T
    · exact (eq a m).le
    · simpa [shift,List.count_eq_zero.mpr m] using low a ma m

end CompressedJump.Scheduler.Fast
