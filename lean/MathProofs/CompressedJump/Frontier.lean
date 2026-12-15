import MathProofs.CompressedJump.Limit

/-! # Finding the last complete copy using quotient arithmetic -/
namespace CompressedJump.Scheduler
open Batch
variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]

variable (types : List α) (h : α → Nat) (tie : α → α → Bool) (N : Nat)

def limit (p : Option α) (r : α → Int) (u : List α) (x y : α) :=
  if active types r y && (edge p x == edge p y) then
    deadline N (u.count x) (u.count y) (margin h tie r x y)
  else N

/-- Intersect the pairwise deadlines as we walk one base, with the
predecessor at a repeat seam. No expanded word is constructed. -/
def frontier (u : List α) (p : Option α) (r : α → Int) : List α → Nat
  | [] => N
  | x :: s => min (cap N (limit types h tie N p r u x) types)
      (frontier u (some x) (spend r [x]) s)

variable {u s w : List α} {p : Option α} {r : α → Int} {i j n : Nat}

theorem frontier_bound (all : ∀ a, a ∈ types) (b : Reserve r u s i)
    (run : Run (table h tie) p (shift r u i) s) (le : i ≤ N) :
    i ≤ frontier types h tie N u p r s := by
  induction s generalizing p r with
  | nil => exact le
  | cons x s ih =>
    rw [Run,shift_debit] at run
    rw [frontier,le_min_iff,le_cap]
    refine ⟨⟨le,fun y hy => ?_⟩,ih (b.tail) run.2⟩
    unfold limit
    split
    · next hit =>
      rw [Bool.and_eq_true,active_correct types all,beq_iff_eq] at hit
      have cmp := run.1.2 y ((b.active y).mpr hit.1)
      have win := (cmp.resolve_left (by omega)).2
      exact deadline_bound _ _ _ _ le ((leads_linear ..).mp win)
    · exact le

theorem frontier_run (all : ∀ a, a ∈ types) (b : Reserve r u s i)
    (run : Run (table h tie) p (shift r u i) s)
    (d : Reserve r u s j) (ij : i ≤ j) (le : j ≤ frontier types h tie N u p r s) :
    Run (table h tie) p (shift r u j) s := by
  induction s generalizing p r with
  | nil => trivial
  | cons x s ih =>
    rw [Run,shift_debit] at run ⊢
    rw [frontier,le_min_iff,le_cap] at le
    refine ⟨⟨(d.active x).mpr ((b.active x).mp run.1.1),fun y hy => ?_⟩,
      ih b.tail run.2 d.tail le.2⟩
    have act := (d.active y).mp hy
    rcases run.1.2 y ((b.active y).mpr act) with better | ⟨eq,l⟩
    · exact .inl better
    have lim := le.1.2 y (all y)
    simp only [limit,Bool.and_eq_true,active_correct types all,beq_iff_eq,
      act,eq,ite_true,true_and] at lim
    exact .inr ⟨eq,(leads_linear ..).mpr
      (before_deadline N _ _ _ ((leads_linear ..).mp l) ij lim)⟩

def bound (p : Option α) (r : α → Int) (u : List α) : Nat :=
  min (capacity types N r u) (frontier types h tie N u (last p u) r u + 2)

theorem bound_upper (all : ∀ a, a ∈ types)
    (budget : Budget (inventory w) u n) (le : n ≤ N)
    (run : Run (table h tie) p (inventory w) (copies u n)) :
    n ≤ bound types h tie N p (inventory w) u := by
  rw [bound,le_min_iff,le_capacity all]
  refine ⟨⟨le,budget⟩,?_⟩
  match n with
  | 0 | 1 | 2 => omega
  | n+3 =>
    have a := (run_copies ..).mp run
    have b := frontier_bound types h tie N all (budget.reserve (i := n+1) (by omega))
      (a.2 (n+1) (by omega) (by omega)) (by omega)
    omega

/-- An accepted second copy suffices to launch the interior.
The last potentially exhausting copy is tested separately. -/
theorem bound_lower (all : ∀ a, a ∈ types)
    (run : Run (table h tie) p (inventory w) (copies u 2))
    (l : n+2 ≤ bound types h tie N p (inventory w) u) :
    Run (table h tie) p (inventory w) (copies u (n+1)) := by
  rw [bound,le_min_iff,le_capacity all] at l
  have a := (run_copies ..).mp run
  rw [run_copies]
  refine ⟨a.1,fun i lo hi => ?_⟩
  exact frontier_run types h tie N all (l.1.2.reserve (by omega))
    (a.2 1 le_rfl le_rfl) (l.1.2.reserve (by omega)) lo (by omega)


/-- At most three power tests. For two or more correct copies the
deadline can overestimate the true maximum by at most one. -/
def exponent (p : Option α) (r : α → Int) (u : List α) : Nat :=
  let m := bound types h tie N p r u
  let test := accepts types h tie p r u
  if test m then m else if test (m-1) then m-1 else if test 1 then 1 else 0

omit [PartialOrder α] [DecidableLE α] [DecidableLT α] [DecidableEq α] in
theorem fewer {a b : Nat} (le : a ≤ b) (sub : copies u b <+: w) : copies u a <+: w := by
  rw [← Nat.add_sub_of_le le,copies_add] at sub
  exact (List.prefix_append ..).trans sub

theorem exponent_spec (all : ∀ a, a ∈ types) (sep : Separated (table h tie))
    (run : Run (table h tie) p (inventory w) w) (u : List α) :
    let k := exponent types h tie N p (inventory w) u
    copies u k <+: w ∧ k ≤ N ∧ ∀ n ≤ N, copies u n <+: w → n ≤ k := by
  let m := bound types h tie N p (inventory w) u
  have small : m ≤ N := by
    unfold m bound
    exact (le_capacity all |>.mp (Nat.le_refl (capacity types N (inventory w) u))).1
      |>.trans' (min_le_left _ _)
  have upper (n) (le : n ≤ N) (sub : copies u n <+: w) : n ≤ m := by
    have budget : Budget (inventory w) u n := by
      intro a
      have := sub.sublist.count_le a
      rw [copies_count] at this
      unfold inventory; exact_mod_cast this
    exact bound_upper types h tie N all budget le ((prefix_run sep run).mpr sub)
  have test := accepts_iff types h tie all sep run u
  unfold exponent
  dsimp only
  split
  · next yes => exact ⟨(test _).mp yes,small,upper⟩
  · next bad =>
    have fail : ¬ copies u m <+: w := fun h => bad ((test _).mpr h)
    have strict (n) (le : n ≤ N) (sub : copies u n <+: w) : n < m :=
      lt_of_le_of_ne (upper n le sub) (fun eq => fail (eq ▸ sub))
    split
    · next yes => exact ⟨(test _).mp yes,(Nat.sub_le _ _).trans small,
        fun n le sub => Nat.le_sub_one_of_lt (strict n le sub)⟩
    · next no =>
      have low (n) (le : n ≤ N) (sub : copies u n <+: w) : n ≤ 1 := by
        by_contra lt
        have two := (prefix_run sep run).mpr (fewer (show 2 ≤ n by omega) sub)
        have mn := strict n le sub
        have ok := bound_lower types h tie N all two
          (show m-2+2 ≤ bound types h tie N p (inventory w) u from
            show m-2+2 ≤ m by omega)
        rw [show m-2+1 = m-1 by omega] at ok
        exact no ((test _).mpr ((prefix_run sep run).mp ok))
      split
      · next yes =>
        have one := (test _).mp yes
        by_cases pos : 1 ≤ N
        · exact ⟨one,pos,low⟩
        have z : m = 0 := by omega
        exfalso; apply fail; simp [z,copies]
      · next bad1 =>
        refine ⟨by simp [copies],Nat.zero_le _,fun n le sub => ?_⟩
        by_contra lt
        exact bad1 ((test _).mpr (fewer (by omega) sub))

end CompressedJump.Scheduler
