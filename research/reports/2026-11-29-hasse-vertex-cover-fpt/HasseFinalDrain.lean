import HasseUnaryFlow

/-! A reachable checkpoint inside a terminating unary drain. Its
counter is a label of the compiled program. The other stacks already
have their final contents, even when the continuation is a caller. -/
namespace HasseCounting.Stack

variable {K L : Type}

/-- Follow the right branches of a sequence to its last component. -/
def Flow.lastEntry : (p : Flow K) → (p.Lbl → L) → L → L
  | .seq _ q, addr, next => Flow.lastEntry q (fun x => addr (.inr x)) next
  | p, addr, next => p.entry addr next

variable [DecidableEq K]

/-- At r remaining marks the loop has r pops and one empty test left.
Vary the embedding so the same proof covers a flow with a private halt
and each of its occurrences in a controller. -/
structure FinalDrain (A : K) (k : ℕ) (p : Flow K) (s t : Store K) (n : ℕ) : Prop where
  run : Runs p s t n
  bound : k + 1 ≤ n
  reach : ∀ {M : Type} {P : Program K M} {addr : p.Lbl → M} {next : M},
    Placed P p addr next → ∀ r ≤ k,
      Trace P (some (p.entry addr next)) s (some (p.lastEntry addr next))
        (Function.update t A (unary r)) (n - (r+1))

namespace FinalDrain
variable {A : K} {k a b : ℕ} {p q : Flow K} {s t u : Store K}

private theorem pops {P : Program K L} {addr : (dropAll A).Lbl → L} {next : L}
    (place : Placed P (dropAll A) addr next) (r m : ℕ) (h : s A = unary (r+m)) :
    Trace P (some (addr (.inl ()))) s (some (addr (.inl ())))
      (Function.update s A (unary r)) m := by
  induction m generalizing s with
  | zero =>
    rw [Nat.add_zero] at h
    rw [← h, Function.update_eq_self]
    exact .refl
  | succ m ih =>
    have step : execute (dropAllCode A) s =
        (some true, Function.update s A (unary (r+m))) := by
      rw [Nat.add_succ, unary_succ] at h
      simp [dropAllCode, execute, h]
    have tail := ih (s := Function.update s A (unary (r+m))) (Function.update_self ..)
    rw [Function.update_idem] at tail
    exact .step ((congrArg (fun c => execute c s) (place (.inl ()))).trans
      (execute_relabel_eq step)) tail

theorem start (h : s A = unary k) :
    FinalDrain A k (dropAll A) s (Function.update s A []) (k+1) := by
  refine ⟨(dropAll_eq (A := A) (s := s) _ h).congr rfl (by rw [length_unary]), le_rfl, ?_⟩
  intro M P addr next place r hr
  rw [Function.update_idem, show k+1-(r+1) = k-r by omega]
  exact pops place r (k-r) (by rw [Nat.add_sub_of_le hr, h])

/-- The prefix is charged at its actual duration. -/
theorem prepend (back : FinalDrain A k q t u b) (front : Runs p s t a) :
    FinalDrain A k (.seq p q) s u (a+b) := by
  have le := back.bound
  refine ⟨front.seq back.run, by omega, ?_⟩
  intro M P addr next place r hr
  have left : Placed P p (fun x => addr (.inl x))
      (q.entry (fun x => addr (.inr x)) next) := fun x => place (.inl x)
  have right : Placed P q (fun x => addr (.inr x)) next := fun x => place (.inr x)
  rw [show a+b-(r+1) = b-(r+1)+a by omega]
  exact (front.trace left).append (back.reach right r hr)

theorem congr (h : FinalDrain A k p s t a) (ht : t = u) (ha : a = b) :
    FinalDrain A k p s u b := ht ▸ ha ▸ h

end FinalDrain
end HasseCounting.Stack
