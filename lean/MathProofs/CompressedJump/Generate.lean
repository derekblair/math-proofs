import MathProofs.CompressedJump.Parse

/-! # Executable generation from quotient keys and multiplicities -/
namespace CompressedJump.Scheduler
open Batch
variable {α : Type*} {B N : Nat} {w : List α} {z : Factor α}

def exitPred (p : Option α) (z : Factor α) := if z.2 = 0 then p else last p z.1

theorem exit_eq (p : Option α) (z : Factor α) :
    exitPred p z = last p (copies z.1 z.2) := by
  obtain ⟨u,n⟩ := z
  cases n with
  | zero => rfl
  | succ n => exact (last_copies p u n).symm

theorem Longest.empty (l : Longest B N w z) (wide : 0 < B) :
    span z = 0 ↔ w = [] := by
  constructor
  · intro zero
    cases w with
    | nil => rfl
    | cons a w =>
      have := l.wins [a] 1 wide ⟨w,rfl⟩
      simp [zero] at this
  · intro e
    have := l.initial.length_le
    rw [e,List.length_nil,copies_length] at this
    exact Nat.eq_zero_of_le_zero this

variable [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
variable (types : List α) (h : α → Nat) (tie : α → α → Bool) (B N : Nat)
    {p : Option α}

/-- Each iteration writes one factor, updates counts by multiplication
and propagates the last label. Fuel counts factors, never copies. -/
def emit : Nat → Option α → (α → Int) → Code α
  | 0, _, _ => []
  | fuel+1, p, r =>
    let z := longest types h tie B N p r
    if span z = 0 then []
    else z :: emit fuel (exitPred p z) (shift r z.1 z.2)

structure Output (fuel : Nat) (w : List α) (p : Option α) : Prop where
  exact_word : decode (emit types h tie B N fuel p (inventory w)) = w
  width : Narrow B (emit types h tie B N fuel p (inventory w))
  size : (emit types h tie B N fuel p (inventory w)).length ≤ fuel
  exp : ∀ b ∈ emit types h tie B N fuel p (inventory w), b.2 ≤ N

theorem empty_output (all : ∀ a, a ∈ types) (sep : Separated (table h tie))
    (wide : 0 < B) (fuel : Nat) (p : Option α) :
    Output types h tie B N fuel [] p := by
  have e : emit types h tie B N fuel p (inventory []) = [] := by
    cases fuel with
    | zero => rfl
    | succ n =>
      have l := longest_spec types h tie B N all sep (p := p) (w := []) trivial (Nat.zero_le _)
      rw [emit]
      exact ite_eq_left ((l.empty wide).mpr rfl)
  constructor <;> simp [e,Narrow]

theorem advance (all : ∀ a, a ∈ types) (sep : Separated (table h tie))
    (wide : 0 < B) (run : Run (table h tie) p (inventory w) w)
    (sz : w.length ≤ N) (fuel : Nat) :
    ∃ z v, Longest B N w z ∧ w = copies z.1 z.2 ++ v ∧
      Run (table h tie) (exitPred p z) (inventory v) v ∧
      (Output types h tie B N fuel v (exitPred p z) →
        Output types h tie B N (fuel+1) w p) := by
  let z := longest types h tie B N p (inventory w)
  have l : Longest B N w z := longest_spec types h tie B N all sep run sz
  obtain ⟨v,e⟩ := l.initial
  have debit' : spend (inventory w) (copies z.1 z.2) = inventory v := by
    have cnt (a) := congrArg (List.count a) e
    funext a
    specialize cnt a
    rw [List.count_append] at cnt
    unfold spend inventory; omega
  have tail := run
  conv at tail => rhs; rw [← e]
  rw [run_append,debit',← exit_eq] at tail
  refine ⟨z,v,l,e.symm,tail.2,fun out => ?_⟩
  by_cases emp : span z = 0
  · rw [(l.empty wide).mp emp]
    exact empty_output types h tie B N all sep wide _ _
  have eq : emit types h tie B N (fuel+1) p (inventory w) =
      z :: emit types h tie B N fuel (exitPred p z) (inventory v) := by
    rw [spend_copies] at debit'
    rw [emit]
    rw [ite_eq_right emp,debit']
  constructor
  · rw [eq,decode_cons,out.exact_word,e]
  · rw [eq]; exact narrow_cons.mpr ⟨l.narrow,out.width⟩
  · rw [eq,List.length_cons]; exact Nat.succ_le_succ out.size
  · rw [eq]; intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact l.exponent_le
    · exact out.exp _ hb

/-- For any flat encoding of the desired greedy trace, two iterations
per factor suffice. The encoding is a proof witness only. -/
theorem emit_suffix (all : ∀ a, a ∈ types) (sep : Separated (table h tie)) (wide : 0 < B)
    (run : Run (table h tie) p (inventory w) w) (size : w.length ≤ N)
    (c : Code α) (hc : Narrow B c) (sub : w <:+ decode c)
    (fuel : Nat) (enough : 2*c.length ≤ fuel) : Output types h tie B N fuel w p := by
  induction c generalizing p w fuel with
  | nil =>
    have emp := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero sub.length_le)
    rw [emp]
    exact empty_output types h tie B N all sep wide _ _
  | cons b c ih =>
    obtain ⟨a,n⟩ := b
    rw [decode_cons] at sub
    rw [List.length_cons] at enough
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1+1 := ⟨fuel-2,by omega⟩
    obtain ⟨z,v,l,e,gv,first⟩ := advance types h tie B N all sep wide run size (k+1)
    apply first
    have lv := congrArg List.length e
    rw [List.length_append,copies_length] at lv
    have vs := (show v <:+ w from ⟨_,e.symm⟩).trans sub
    have limit := l.first sub (narrow_cons.mp hc).1
    unfold span at limit
    obtain ⟨y,s,m,f,gs,second⟩ := advance types h tie B N all sep wide gv (by omega) k
    apply second
    have ls := congrArg List.length f
    rw [List.length_append,copies_length] at ls
    have ss := (show s <:+ v from ⟨_,f.symm⟩).trans vs
    have endbound := m.second vs (by omega)
    unfold span at endbound
    exact ih gs (by omega) (narrow_cons.mp hc).2 (suffix_short ss (by omega)) k (by omega)

end CompressedJump.Scheduler
