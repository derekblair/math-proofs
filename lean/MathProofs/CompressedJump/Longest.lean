import MathProofs.CompressedJump.Frontier

/-! # Finding a longest admissible power from the bounded preview -/
namespace CompressedJump.Scheduler
open Batch
variable {α : Type*}

abbrev Factor (α : Type*) := List α × Nat

def span (b : Factor α) := b.2 * b.1.length

def select (candidate : Nat → Factor α) : Nat → Factor α
  | 0 => ([],0)
  | n+1 =>
    let a := candidate (n+1)
    let b := select candidate n
    if span b < span a then a else b

theorem select_spec (candidate : Nat → Factor α) (B : Nat) :
    let z := select candidate B
    (z = ([],0) ∨ ∃ i, 1 ≤ i ∧ i ≤ B ∧ z = candidate i) ∧
    ∀ i, 1 ≤ i → i ≤ B → span (candidate i) ≤ span z := by
  induction B with
  | zero => exact ⟨.inl rfl,fun i l h => by omega⟩
  | succ n ih =>
    obtain ⟨wherefrom,win⟩ := ih
    rw [select]
    dsimp only
    split
    · next gt =>
      refine ⟨.inr ⟨n+1,by omega,le_rfl,rfl⟩,fun i l h => ?_⟩
      by_cases e : i = n+1
      · subst i; exact le_rfl
      exact (win i l (by omega)).trans gt.le
    · next le =>
      refine ⟨wherefrom.imp_right ?_,fun i l h => ?_⟩
      · rintro ⟨i,l,h,e⟩; exact ⟨i,l,by omega,e⟩
      by_cases e : i = n+1
      · subst i; exact Nat.le_of_not_gt le
      exact win i l (by omega)

structure Longest (B N : Nat) (w : List α) (z : Factor α) : Prop where
  initial : copies z.1 z.2 <+: w
  narrow : z.1.length ≤ B
  exponent_le : z.2 ≤ N
  wins : ∀ u n, u.length ≤ B → copies u n <+: w → n*u.length ≤ span z

variable [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
variable (types : List α) (h : α → Nat) (tie : α → α → Bool) (B N : Nat)
    {p : Option α} {w : List α}

/-- Compute at most B literal steps once. Try the arithmetic exponent
on each prefix length. All lengths and scores are measured on powers. -/
def longest (p : Option α) (r : α → Int) : Factor α :=
  let front := preview types h tie B p r
  select (fun i =>
    let u := front.take i
    (u,exponent types h tie N p r u)) B

theorem longest_spec (all : ∀ a, a ∈ types) (sep : Separated (table h tie))
    (run : Run (table h tie) p (inventory w) w) (size : w.length ≤ N) :
    Longest B N w (longest types h tie B N p (inventory w)) := by
  let cand : Nat → Factor α := fun i =>
    let u := (w.take B).take i
    (u,exponent types h tie N p (inventory w) u)
  have spec := exponent_spec types h tie N all sep run
  unfold longest
  rw [preview_eq _ _ _ all sep run]
  change Longest B N w (select cand B)
  obtain ⟨origin,win⟩ := select_spec cand B
  have props : copies (select cand B).1 (select cand B).2 <+: w ∧
      (select cand B).1.length ≤ B ∧ (select cand B).2 ≤ N := by
    rcases origin with e | ⟨i,_,le,e⟩
    · simp [e,copies]
    rw [e]
    exact ⟨(spec _).1,by simp [cand],(spec _).2.1⟩
  refine ⟨props.1,props.2.1,props.2.2,fun u n l sub => ?_⟩
  by_cases z : n = 0 ∨ u.length = 0
  · rcases z with z | z <;> simp [z]
  have pos : 1 ≤ u.length := by omega
  have small := sub.length_le
  rw [copies_length] at small
  have one := Nat.mul_le_mul_left n pos
  rw [Nat.mul_one] at one
  have pre : u <+: w := by simpa [copies] using fewer (show 1 ≤ n by omega) sub
  have e : (w.take B).take u.length = u := by
    rw [List.take_take,min_eq_left l,← List.prefix_iff_eq_take.mp pre]
  have mx := win _ pos l
  simp only [cand,span,e] at mx
  exact (Nat.mul_le_mul_right _ ((spec u).2.2 n (by omega) sub)).trans mx

end CompressedJump.Scheduler
