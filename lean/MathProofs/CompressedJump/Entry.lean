import MathProofs.CompressedJump.LeaderPhase

/-! # Choosing a phase entry and retaining the last literal -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α] {s : Data α} {A B T U u v : List α}
    {x y z d : α} {f r : α → Int} {mode : Mode} {H : Int} {k n : Nat}

variable [PartialOrder α] [DecidableLE α] {p : Option α} {types : List α}

omit [DecidableEq α] in
theorem pick_of_choice (act : ∀ a, a ∈ A ↔ Active r a)
    (nd : A.Nodup) (many : 2 ≤ A.length) (hx : x ∈ A)
    (c : Choice s.key (some x) r y) : Pick s.key.tie A (some x) (value s r) y := by
  have j (b) (hb : b ∈ A) (ne : some x ≠ some b) : edge (some x) b = 1 :=
    active_jump ((act x).mp hx) ((act _).mp hb) (fun e => ne (by rw [e]))
  have my := (act _).mpr c.1
  have ne : some x ≠ some y := by
    obtain ⟨b,hb,h⟩ := room nd many (some x)
    have cmp := c.2 b ((act b).mp hb)
    rw [j b hb h] at cmp
    intro eq; have e := Option.some.inj eq; subst y
    rw [edge_self] at cmp; omega
  refine ⟨my,ne,fun b hb h => ?_⟩
  have cmp := c.2 b ((act b).mp hb)
  rw [j b hb h,j y my ne] at cmp
  exact (cmp.resolve_left (by decide)).2

theorem phase_path (act : ∀ a, a ∈ A ↔ Active (inventory (z :: v)) a)
    (nd : A.Nodup) (many : 2 ≤ A.length) (sub : u ⊆ z :: v) (hx : x ∈ A)
    (run : Run s.key (some x) (inventory (u ++ z :: v)) (u ++ z :: v)) :
    Walk s.key.tie true A (some x) (value s (inventory (u ++ z :: v))) (u ++ [z]) := by
  induction u generalizing x with
  | nil =>
    rw [List.nil_append,Run] at run
    exact ⟨pick_of_choice act nd many hx run.1,trivial⟩
  | cons a u ih =>
    rw [List.cons_append,Run,debit] at run
    have pick := pick_of_choice (s := s) (fun b => (act b).trans (active_prefix sub b).symm)
      nd many hx run.1
    rw [List.cons_append,List.cons_append,Walk,← value_spend,debit]
    exact ⟨pick,ih (fun _ m => sub (List.mem_cons_of_mem _ m)) pick.1 run.2⟩

def compareEntry (s : Data α) (r : α → Int) (p : Option α) (a b : α) :=
  decide (edge p a < edge p b) || ((edge p a == edge p b) && compareHeight s r a b)

omit [DecidableEq α] in
theorem entry_eq (ok : Correct s) (act : ∀ a, a ∈ A ↔ Active r a)
    (c : Choice s.key p r y) : best (compareEntry s r p) A = some y := by
  have cmp (a b) : compareEntry s r p a b = true ↔
      edge p a < edge p b ∨ (edge p a = edge p b ∧ Leads s.key r b a) := by
    simp only [compareEntry,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,height_iff]
  refine winner_eq ((act _).mpr c.1) (fun a m => (cmp _ _).mpr (c.2 a ((act a).mp m))) ?_
  intro a m h
  rcases (cmp _ _).mp h with l | ⟨e,t⟩ <;>
    rcases c.2 a ((act _).mp m) with l' | ⟨e',t'⟩ <;> try omega
  exact unique ok t t'

omit [PartialOrder α] [DecidableLE α] in
theorem left_over (u v : List α) :
    spend (inventory (u ++ v)) u = inventory v := by
  funext a;simp [inventory,spend,List.count_append];omega

variable [DecidableLT α]

def stage (s : Data α) (q : Nat) (A : List α) (p : Option α) (r : α → Int) : Code α :=
  match best (compareEntry s r p) A with
  | none => []
  | some a =>
    if A.length = 1 then [([a],(r a).toNat)]
    else if r a = 1 then [([a],1)]
    else ([a],1) :: loop s A (ticks q) (debitBase 1 r [a]) a .fast

omit [DecidableLT α] in
theorem stage_size (s : Data α) {q : Nat} (size : A.length ≤ q) (p : Option α) (r : α → Int) :
    Narrow (2*q) (stage s q A p r) ∧ (stage s q A p r).length ≤ ticks q + 1 := by
  by_cases emp : A = []
  · simp [emp,stage,best,Narrow]
  have := List.length_pos_iff.mpr emp
  simp only [stage]
  split
  · simp [Narrow]
  · next a _ =>
    have single (k) : Narrow (2*q) [([a],k)] := narrow_cons.mpr ⟨by simp;omega,by simp [Narrow]⟩
    split
    · exact ⟨single _,by simp⟩
    split
    · exact ⟨single _,by simp⟩
    · exact ⟨prepend (by simp;omega) (widen (loop_width _ _ _ _ _ this _) (by omega)),
        Nat.succ_le_succ (loop_length ..)⟩

end CompressedJump.Scheduler.Fast
