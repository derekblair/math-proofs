import MathProofs.CompressedJump.NearPhase

/-! # A paired move either admits another runner or reaches the terminal regime -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α] {s : Data α} {A B T U u v : List α}
    {x y z d : α} {f r : α → Int} {mode : Mode} {H : Int} {k n : Nat}

omit [DecidableEq α] in
theorem last_weave {p : Option α} (ne : 0 < T.length) (out : d ∉ T) :
    last p (weave d T) ≠ some d := by
  induction T generalizing p with
  | nil => contradiction
  | cons a t ih =>
    have diff : d ≠ a := fun h => out (List.mem_cons.mpr (.inl h))
    have m : d ∉ t := fun h => out (List.mem_cons_of_mem _ h)
    cases t with
    | nil => exact fun e => diff (Option.some.inj e.symm)
    | cons b t => exact ih (p := some a) (by simp) m

theorem leader_event (dom : Dominates A f d) (e : A.Perm (d :: B))
    (away : d ∉ B) (nd : B.Nodup) (t : Top B f H T) (ne : 0 < T.length)
    (pos : ∀ a ∈ A, 0 < r a) {N : Nat} (cap : ∀ a ∈ A, r a ≤ N)
    (eq : k = pairedRounds N B r f H d T.length) (pk : 0 < k) :
    let g := shift f (weave d T) k
    let p := shift r (weave d T) k
    Dominates A g d ∧
      ((∃ U, Top B g (H-k) U ∧ T.length < U.length) ∨
        (Top B g (H-k) T ∧ Near d g p (H-k) T)) := by
  intro g p
  have sub : B ⊆ A := fun a m => e.symm.subset (List.mem_cons_of_mem _ m)
  have bp := fun a m => pos _ (sub (a := a) m)
  have stock := pos _ dom.1
  obtain ⟨le,_,lead⟩ := (paired_iff t ne bp stock).mp eq.le
  have low := ((rounds_iff t bp).mp le).2.2
  have out : d ∉ T := fun m => away (t.sub m)
  have same (a) (ma : a ∈ B) : shift f T k a = g a := by
    have h : d ≠ a := fun he => away (he ▸ ma)
    simp [g,shift,woven_count,h]
  have cost (v : α → Int) : shift v (weave d T) k d = v d - k*(T.length : Int) := by
    simp [shift,woven_count,List.count_eq_zero.mpr out]
  have higher : H - k < g d := by
    dsimp only [g];rw [cost]
    cases k with
    | zero => omega
    | succ i =>
      have := lead i (by omega)
      rw [Int.mul_sub,Int.mul_one] at this
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul];omega
  have remains {U} (top : Top B (shift f T k) (H-k) U) : Dominates A g d := by
    refine ⟨dom.1,fun a ma ad => ?_⟩
    have m := (List.mem_cons.mp (e.subset ma)).resolve_left ad
    rw [← same a m];exact lt_of_le_of_lt (top.bound a m) higher
  rcases advance t nd low with ⟨U,tu,grow⟩ | ⟨tu,no⟩
  · exact ⟨remains tu,.inl ⟨U,rebase tu .rfl same,grow⟩⟩
  refine ⟨remains tu,.inr ⟨rebase tu .rfl same,?_⟩⟩
  rcases paired_end t ne bp (fun a m => cap a (sub m)) stock eq with stop | h | h
  · obtain ⟨a,m,h⟩ := stop.resolve_right no
    have diff : d ≠ a := fun he => out (he ▸ m)
    exact .inl ⟨a,m,by simp [p,shift,woven_count,diff,t.nd.count_of_mem m,h]⟩
  · exact .inr (.inl (by dsimp only [p];rwa [cost]))
  · exact .inr (.inr (by dsimp only [g];rwa [cost]))

end CompressedJump.Scheduler.Fast
