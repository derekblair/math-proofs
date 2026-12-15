import MathProofs.CompressedJump.Dominant
import MathProofs.CompressedJump.Limit

/-! # Direct batching on a tied top set

This is a local rule for the direct scheduler. The same calculation applies
to unblocked competitors in a dominant phase. No exponent search or
scan over ordered pairs occurs in the rule.
-/
namespace CompressedJump.Scheduler.Bulk
open Batch

variable {α : Type*} {A T : List α} {f r : α → Int} {H : Int}
    {R : α → α → Prop} {ban : Bool} {p : Option α} {k N : Nat}

/-- One row per active type. Top types must retain a copy. Lower types
must not reach the top before the final boundary. -/
def rounds (N : Nat) (A : List α) (r f : α → Int) (H : Int) :=
  cap N (fun a => if f a = H then (r a - 1).toNat else (H - f a).toNat) A

theorem rounds_iff (t : Top A f H T) (pos : ∀ a ∈ A, 0 < r a) :
    k ≤ rounds N A r f H ↔
      k ≤ N ∧ (∀ a ∈ T, (k : Int) < r a) ∧
        ∀ a ∈ A, a ∉ T → f a ≤ H - k := by
  rw [rounds,le_cap]
  refine and_congr_right fun _ => ⟨fun le => ⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨ma,eq⟩ := (t.mem a).mp ha
    have := pos a ma
    specialize le a ma
    rw [ite_eq_left eq] at le
    omega
  · intro a ma out
    have := t.bound a ma
    specialize le a ma
    rw [ite_eq_right (fun e => out ((t.mem a).mpr ⟨ma,e⟩))] at le
    omega
  · rintro ⟨stock,low⟩ a ma
    split
    · next e => have := stock a ((t.mem a).mpr ⟨ma,e⟩);omega
    · next e =>
      have := low a ma (fun m => e ((t.mem _).mp m).2)
      omega

variable [DecidableEq α]

theorem one (t : Top A f H T) (b : Block R p T) (self : ∀ a ∈ T, R a a) :
    Walk R ban A p f T := by
  induction T generalizing f p with
  | nil => trivial
  | cons a v ih =>
    have m : a ∈ a :: v := by simp
    obtain ⟨ma,eq⟩ := (t.mem _).mp m
    have nd := List.nodup_cons.mp t.nd
    rw [Block] at b
    rw [Walk]
    refine ⟨⟨ma,b.1,fun y my free => ?_⟩,?_⟩
    · have le := t.bound y my
      rcases le.eq_or_lt with e | lt
      · refine .inr ⟨e.trans eq.symm,?_⟩
        rcases List.mem_cons.mp ((t.mem _).mpr ⟨my,e⟩) with rfl | hy
        · exact self _ m
        · exact b.2.1 _ hy free
      · exact .inl (lt.trans_eq eq.symm)
    · have top := t.pop m
      rw [List.erase_cons_head] at top
      apply ih top _ (fun y hy => self _ (List.mem_cons_of_mem _ hy))
      cases v with
      | nil => trivial
      | cons x u =>
        have ax : a ≠ x := fun e => nd.1 (by simp [e])
        have ord := List.pairwise_cons.mp b.2.2
        exact ⟨by simp [after,ax],fun y hy _ => ord.1 _ hy,ord.2⟩

theorem append {u v : List α} (ne : u ≠ []) (first : Walk R ban A p f u)
    (rest : Walk R ban A (stop ban u) (spend f u) v) :
    Walk R ban A p f (u ++ v) := by
  induction u generalizing p f with
  | nil => contradiction
  | cons a u ih =>
    rw [Walk] at first
    refine ⟨first.1,?_⟩
    by_cases emp : u = []
    · subst u; exact rest
    rw [stop_cons _ _ emp,show a :: u = [a] ++ u by rfl,spend_append] at rest
    exact ih emp first.2 rest

theorem keep_top (t : Top A f H T)
    (low : ∀ a ∈ A, a ∉ T → f a ≤ H - ((k+1 : Nat) : Int)) (pos : 0 < k) :
    Top A (spend f T) (H-1) T ∧
      ∀ a ∈ A, a ∉ T → spend f T a ≤ H-1-k := by
  have dec (a) (m : a ∈ T) : spend f T a = H-1 := by
    simp [spend,t.nd.count_of_mem m,((t.mem _).mp m).2]
  have small (a) (ma : a ∈ A) (out : a ∉ T) : spend f T a ≤ H-1-k := by
    have := low a ma out
    unfold spend; omega
  refine ⟨⟨t.nd,fun a => ⟨fun m => ⟨t.sub m,dec a m⟩,?_⟩,?_⟩,small⟩
  · rintro ⟨ma,e⟩
    by_contra out
    have := small _ ma out;omega
  · intro a ma
    by_cases m : a ∈ T
    · exact (dec a m).le
    · have := small a ma m;omega

theorem repeat_round (t : Top A f H T) (ne : T ≠ []) (b : Block R p T)
    (stable : Block R (stop ban T) T) (self : ∀ a ∈ T, R a a)
    (low : ∀ a ∈ A, a ∉ T → f a ≤ H - k) :
    Walk R ban A p f (copies T k) := by
  induction k generalizing f H p with
  | zero => trivial
  | succ k ih =>
    rw [copies_front]
    apply append ne (one t b self)
    by_cases pos : 0 < k
    · obtain ⟨top,le⟩ := keep_top t low pos
      exact ih top stable le
    · rw [show k = 0 by omega]; trivial

end CompressedJump.Scheduler.Bulk
