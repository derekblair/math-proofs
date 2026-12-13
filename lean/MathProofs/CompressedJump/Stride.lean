import MathProofs.CompressedJump.Bulk

/-! # Whole dominant rounds and the sharp gap cutoff -/
namespace CompressedJump.Scheduler.Bulk
open Batch

variable {α : Type*} {A T u : List α} {f r : α → Int} {H : Int} {d : α}
    {R : α → α → Prop} {p : Option α} {k m N : Nat}

/-- G is the height advantage at entry. An entire group of m pairs is
allowed exactly while the advantage before the group exceeds m. -/
def gapLimit (N m : Nat) (G : Int) :=
  if G ≤ m then 0 else if m = 1 then N else 1 + (G - m - 1).toNat / (m-1)

theorem gap_exact {G : Int} (nonempty : 0 < m) (le : k+1 ≤ N) :
    k+1 ≤ gapLimit N m G ↔ (m : Int) + k*((m : Int)-1) < G := by
  unfold gapLimit
  have pos := Int.mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ (m : Int)-1 by omega)
  split
  · omega
  split
  · next eq => subst m;simp;omega
  · have gt : 0 < m-1 := by omega
    rw [Nat.add_comm 1,Nat.succ_le_succ_iff,Nat.le_div_iff_mul_le gt,
      Int.le_toNat (by omega),Int.natCast_mul,Int.ofNat_sub nonempty]
    simp only [Int.natCast_one]; omega

theorem gap_divisor (nonempty : 1 < m) (small : m ≤ N) : 0 < m-1 ∧ m-1 < N :=
  ⟨by omega,by omega⟩

variable [DecidableEq α]

theorem woven_count (d a : α) (T : List α) : (weave d T).count a =
    (if d = a then T.length else 0) + T.count a := by
  induction T with
  | nil => simp [weave]
  | cons x v ih =>
    change (d :: x :: weave d v).count a = _
    simp only [List.count_cons,ih,List.length_cons,beq_iff_eq]
    split <;> split <;> omega

theorem paired (away : d ∉ A) (self : R d d) (free : p ≠ some d)
    (runners : Walk R false A none f u) (bound : ∀ a ∈ A, f a ≤ H)
    (lead : H + u.length < f d) :
    Walk R true (d :: A) p f (weave d u) := by
  induction u generalizing f p with
  | nil => trivial
  | cons x u ih =>
    rw [Walk] at runners
    have mx := runners.1.1
    have dx : d ≠ x := fun e => away (e.symm ▸ mx)
    rw [List.length_cons,Int.natCast_succ] at lead
    change Walk R true (d :: A) p f (d :: x :: weave d u)
    rw [Walk,Walk]
    refine ⟨⟨by simp,free,?_⟩,⟨List.mem_cons_of_mem _ mx,by simp [after,dx],?_⟩,?_⟩
    · intro y hy _
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inr ⟨rfl,self⟩
      · have := bound y hy; exact .inl (by omega)
    · intro y hy ne
      have dy : d ≠ y := fun e => ne (by simp [after,e])
      rw [use_one,use_one,ite_eq_right dy,ite_eq_right dx]
      exact runners.1.2.2 y ((List.mem_cons.mp hy).resolve_left (Ne.symm dy)) (by simp)
    · apply ih (by simp [after,Ne.symm dx])
      · apply runners.2.congr
        intro a ha
        have da : d ≠ a := fun e => away (e.symm ▸ ha)
        simp only [spend];simp [da]
      · intro a ha
        have := bound a ha
        unfold spend;omega
      · simp only [use_one,ite_eq_right (Ne.symm dx),ite_true];omega

/-- All full rounds allowed by the gap test are valid interleavings.
The lower competitors can meet the top set only at the last boundary. -/
theorem dominant (away : d ∉ A) (self : R d d) (free : p ≠ some d)
    (t : Top A f H T) (nonempty : 0 < T.length) (b : Block R none T)
    (refl : ∀ a ∈ T, R a a) (low : ∀ a ∈ A, a ∉ T → f a ≤ H-k)
    (lead : ∀ i < k, H + T.length + i*((T.length : Int)-1) < f d) :
    Walk R true (d :: A) p f (copies (weave d T) k) := by
  induction k generalizing f H p with
  | zero => trivial
  | succ k ih =>
    have ne := List.ne_nil_of_length_pos nonempty
    have len := weave_length d T
    have runners := one (ban := false) t b refl
    have first := paired away self free runners t.bound (by simpa using lead 0 (by omega))
    rw [copies_front]
    apply append (List.ne_nil_of_length_pos (by omega)) first
    by_cases pos : 0 < k
    case neg => rw [show k = 0 by omega];trivial
    obtain ⟨t',low'⟩ := keep_top t low pos
    have eq (a) (ma : a ∈ A) : spend f (weave d T) a = spend f T a := by
      simp [spend,woven_count,show d ≠ a from fun e => away (e.symm ▸ ma)]
    apply ih (H := H-1)
    · obtain ⟨v,x,e⟩ : ∃ v x, T = v ++ [x] := ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
      have dx : d ≠ x := fun ex => away (ex.symm ▸ t.sub (by rw [e];simp))
      simp [stop,e,weave,last_append,last,Ne.symm dx]
    · exact ⟨t.nd,fun a => by
        rw [t'.mem]; exact and_congr_right (fun ma => by rw [eq a ma]),
        fun a ma => by rw [eq _ ma];exact t'.bound _ ma⟩
    · intro a ma out
      rw [eq _ ma];exact low' a ma out
    · intro i hi
      have := lead (i+1) (by omega)
      have out : d ∉ T := fun m => away (t.sub m)
      simp only [spend,woven_count,ite_true,List.count_eq_zero.mpr out,Nat.add_zero]
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at this
      omega

end CompressedJump.Scheduler.Bulk
