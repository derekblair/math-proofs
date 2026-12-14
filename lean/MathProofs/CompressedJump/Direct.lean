import MathProofs.CompressedJump.Stride

/-! # Applying the direct repeat limits to actual active inventories -/
namespace CompressedJump.Scheduler.Bulk
open Batch

variable {α : Type*} {A T : List α} {f r : α → Int} {H : Int} {d x : α}
    {R : α → α → Prop} {k N : Nat}

def pairedRounds (N : Nat) (A : List α) (r f : α → Int) (H : Int) (d : α) (m : Nat) :=
  min (rounds N A r f H) (min ((r d - 1).toNat / m) (gapLimit N m (f d - H)))

theorem paired_iff (t : Top A f H T) (nonempty : 0 < T.length)
    (pos : ∀ a ∈ A, 0 < r a) (stock : 0 < r d) :
    k ≤ pairedRounds N A r f H d T.length ↔
      k ≤ rounds N A r f H ∧ (k : Int)*T.length < r d ∧
      ∀ i < k, H + T.length + i*((T.length : Int)-1) < f d := by
  rw [pairedRounds,le_min_iff,le_min_iff,Nat.le_div_iff_mul_le nonempty,
    Int.le_toNat (by omega),Int.natCast_mul]
  refine and_congr_right fun le => ?_
  have l := ((rounds_iff t pos).mp le).1
  constructor
  · rintro ⟨st,gap⟩
    refine ⟨by omega,fun i hi => ?_⟩
    have := (gap_exact nonempty (show i+1 ≤ N from hi.trans_le l)).mp
      (show i+1 ≤ _ from Nat.le_trans hi gap)
    omega
  · rintro ⟨st,gap⟩
    refine ⟨by omega,?_⟩
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      apply (gap_exact nonempty l).mpr
      have := gap k (by omega);omega

variable [DecidableEq α]

def Leaves (A : List α) (r : α → Int) (w : List α) := ∀ a ∈ A, 0 < spend r w a

theorem leaves_top (t : Top A f H T) (pos : ∀ a ∈ A, 0 < r a)
    (le : k ≤ rounds N A r f H) : Leaves A r (copies T k) := by
  intro a ma
  rw [spend_copies,shift]
  by_cases m : a ∈ T
  · have := ((rounds_iff t pos).mp le).2.1 a m
    rw [t.nd.count_of_mem m]
    simp;omega
  · simpa [List.count_eq_zero.mpr m] using pos a ma

theorem leaves_paired (away : d ∉ A) (t : Top A f H T) (nonempty : 0 < T.length)
    (pos : ∀ a ∈ A, 0 < r a) (stock : 0 < r d)
    (le : k ≤ pairedRounds N A r f H d T.length) :
    Leaves (d :: A) r (copies (weave d T) k) := by
  obtain ⟨l,st,_⟩ := (paired_iff t nonempty pos stock).mp le
  intro a ma
  rw [spend_copies,shift,woven_count]
  rcases List.mem_cons.mp ma with rfl | ma
  · have out : a ∉ T := fun m => away (t.sub m)
    simp [List.count_eq_zero.mpr out];omega
  · have safe := leaves_top t pos l a ma
    rw [spend_copies,shift] at safe
    simpa [show d ≠ a from fun e => away (e.symm ▸ ma)] using safe

variable [PartialOrder α] [DecidableLE α] {c : Keys α} {w : List α}

def heightsAt (c : Keys α) (r : α → Int) (a : α) := (c.bottom a : Int) + r a

theorem to_run (act : ∀ a, a ∈ A ↔ Active r a) (previous : x ∈ A)
    (left : Leaves A r w) (walk : Walk c.tie true A (some x) (heightsAt c r) w) :
    Run c (some x) r w := by
  induction w generalizing r x with
  | nil => trivial
  | cons y w ih =>
    rw [Walk] at walk
    obtain ⟨⟨my,ne,best⟩,rest⟩ := walk
    have prev := (act x).mp previous
    have now := (act y).mp my
    have j := active_jump prev now (fun e => ne (by rw [e]))
    rw [Run]
    refine ⟨⟨now,fun b hb => ?_⟩,?_⟩
    · by_cases eq : x = b
      · subst b; exact .inl (by rw [edge_self,j];decide)
      exact .inr ⟨(active_jump prev hb eq).trans j.symm,best b ((act b).mpr hb)
        (by simp [eq])⟩
    have pos := left y my
    rw [show y :: w = [y] ++ w by rfl,spend_append,spend] at pos
    have rem : 0 < spend r [y] y := by omega
    have shift' (a) : a ∈ A ↔ Active (spend r [y]) a := by
      rw [act]
      have live (a) : 0 < r a ↔ 0 < spend r [y] a := by
        by_cases e : y = a
        · subst a; exact iff_of_true now.1 rem
        · rw [use_one,ite_eq_right e]
      have zero (a) : r a = 0 ↔ spend r [y] a = 0 := by
        by_cases e : y = a
        · subst a;exact iff_of_false now.1.ne' rem.ne'
        · rw [use_one,ite_eq_right e]
      simp only [Active,← live,← zero]
    have step : spend (heightsAt c r) [y] = heightsAt c (spend r [y]) := by
      funext a; simp only [spend,heightsAt];omega
    rw [step] at rest
    apply ih shift' my _ rest
    intro a ma
    rw [← spend_append]
    exact left a ma

/-- A direct tied batch is a prefix of the *given* greedy word. The
round must be valid both on entry and after itself. -/
theorem tied_prefix (sep : Separated c) (word : Run c (some x) (inventory w) w)
    (act : ∀ a, a ∈ A ↔ Active (inventory w) a) (prev : x ∈ A)
    (t : Top A (heightsAt c (inventory w)) H T) (ne : T ≠ [])
    (first : Block c.tie (some x) T) (again : Block c.tie (stop true T) T)
    (self : ∀ a ∈ T, c.tie a a)
    (le : k ≤ rounds N A (inventory w) (heightsAt c (inventory w)) H) :
    copies T k <+: w := by
  have pos (a) (ma : a ∈ A) := ((act a).mp ma).1
  apply (prefix_run sep word).mp
  exact to_run act prev (leaves_top t pos le)
    (repeat_round t ne first again self ((rounds_iff t pos).mp le).2.2)

/-- A direct dominant batch is a prefix even at the largest exponent
allowed by the three simultaneous restrictions. -/
theorem paired_prefix (sep : Separated c) (word : Run c (some x) (inventory w) w)
    (act : ∀ a, a ∈ d :: A ↔ Active (inventory w) a) (prev : x ∈ A) (away : d ∉ A)
    (t : Top A (heightsAt c (inventory w)) H T) (nonempty : 0 < T.length)
    (first : Block c.tie none T) (self : ∀ a ∈ d :: T, c.tie a a)
    (le : k ≤ pairedRounds N A (inventory w) (heightsAt c (inventory w)) H d T.length) :
    copies (weave d T) k <+: w := by
  have pos (a) (ma : a ∈ A) := ((act a).mp (List.mem_cons_of_mem _ ma)).1
  have stock := ((act d).mp (by simp)).1
  obtain ⟨l,_,g⟩ := (paired_iff t nonempty pos stock).mp le
  apply (prefix_run sep word).mp
  apply to_run act (List.mem_cons_of_mem _ prev) (leaves_paired away t nonempty pos stock le)
  have xd : x ≠ d := fun e => away (e ▸ prev)
  exact dominant away (self _ (by simp)) (by simp [xd]) t nonempty first
    (fun a ha => self a (List.mem_cons_of_mem _ ha)) ((rounds_iff t pos).mp l).2.2 g

end CompressedJump.Scheduler.Bulk
