import HasseMount

/-! A counted loop. A unary limit stack holds the remaining passes and a
unary index stack holds the passes already made. Each pass consumes one
limit cell, runs a body routine on the same stacks and then increments
the index. The body may read the index and must leave both counters as
it found them. The loop trace charges the generation of every index and
sums the exact body costs. -/
namespace HasseCounting.Stack.Loops
open HasseCounting.Stack

variable {K S : Type} [DecidableEq K]

inductive At (S : Type)
  | head | run (s : S) | bump

/-- Run `body` from `s₀` once per limit cell, counting passes on `idx`. -/
def forLoop (idx lim : K) (body : Routine K S Unit) (s₀ : S) : Routine K (At S) Unit
  | .head => .take lim fun
    | some _ => .jump (.inl (.run s₀))
    | none => .jump (.inr ())
  | .run s => (body s).mount (Rename.id K).map
      (Sum.elim (fun t => .inl (.run t)) (fun _ => .inl .bump))
  | .bump => .put idx true (.jump (.inl .head))

variable (idx lim : K) (body : Routine K S Unit) (s₀ : S)

omit [DecidableEq K] in
theorem mounted : Mounted (forLoop idx lim body s₀).prog (Rename.id K) body
    (fun t => .inl (.run t)) (fun _ => .inl .bump) := fun _ => rfl

/-- One pass: the store `P i` has index `i` and limit `n-i`. The body
runs from `P i` with the limit already decremented and must stop at a
store whose index, once incremented, gives `P (i+1)`. -/
theorem loop_trace (n : ℕ) (P : ℕ → Store K) (Q : ℕ → Store K) (c : ℕ → ℕ)
    (hP : ∀ i ≤ n, P i idx = unary i ∧ P i lim = unary (n-i))
    (hQ : ∀ i < n, Function.update (Q i) idx (true :: Q i idx) = P (i+1))
    (hbody : ∀ i < n, Trace body.prog (some (.inl s₀)) (Function.update (P i) lim (unary (n-i-1)))
      (some (.inr ())) (Q i) (c i)) :
    Trace (forLoop idx lim body s₀).prog (some (.inl .head)) (P 0) (some (.inr ())) (P n)
      ((Finset.range n).sum (fun i => c i + 2) + 1) := by
  suffices h : ∀ m ≤ n, Trace (forLoop idx lim body s₀).prog (some (.inl .head)) (P (n-m))
      (some (.inr ())) (P n) ((Finset.range m).sum (fun i => c (n-m+i) + 2) + 1) by
    simpa using h n le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    refine .step ?_ .refl
    have e := (hP n le_rfl).2
    simp only [Nat.sub_zero,Nat.sub_self] at e ⊢
    simp [Routine.prog,forLoop,execute,e,unary]
  | succ m ih =>
    intro hm
    have lt : n-(m+1) < n := by omega
    set i := n-(m+1) with hi
    have next : n-m = i+1 := by omega
    have pi := hP i (by omega)
    have rest := ih (by omega)
    rw [next] at rest
    have b := Trace.mount (mounted idx lim body s₀) (P i) (hbody i lt)
    rw [Rename.id_embed,Rename.id_embed] at b
    have bump : Trace (forLoop idx lim body s₀).prog (some (.inl .bump)) (Q i)
        (some (.inl .head)) (P (i+1)) 1 := by
      refine .step ?_ .refl
      change execute (Code.put idx true (Code.jump (Sum.inl (At.head : At S)))) (Q i) = _
      rw [execute,execute,hQ i lt]
    have first : Trace (forLoop idx lim body s₀).prog (some (.inl .head)) (P i)
        (some (.inl (.run s₀))) (Function.update (P i) lim (unary (n-i-1))) 1 := by
      refine .step ?_ .refl
      have e : P i lim = true :: unary (n-i-1) := by
        rw [pi.2,show n-i = (n-i-1)+1 by omega]
        rfl
      simp only [Routine.prog,forLoop,execute,e,List.head?_cons,List.tail_cons]
    have h := ((first.append b).append bump).append rest
    have sum : (Finset.range (m+1)).sum (fun j => c (i+j) + 2) =
        c i + 2 + (Finset.range m).sum (fun j => c (i+1+j) + 2) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_assoc,Nat.add_comm 1 j]
    rw [sum]
    rw [show (Finset.range m).sum (fun j => c (i+1+j) + 2) + 1 + (1 + (c i + 1)) =
      c i + 2 + (Finset.range m).sum (fun j => c (i+1+j) + 2) + 1 by ring] at h
    exact h

/-- With a constant body cost the loop costs `n*(c+2)+1`. -/
theorem loop_trace_const (n : ℕ) (P Q : ℕ → Store K) (c : ℕ)
    (hP : ∀ i ≤ n, P i idx = unary i ∧ P i lim = unary (n-i))
    (hQ : ∀ i < n, Function.update (Q i) idx (true :: Q i idx) = P (i+1))
    (hbody : ∀ i < n, Trace body.prog (some (.inl s₀)) (Function.update (P i) lim (unary (n-i-1)))
      (some (.inr ())) (Q i) c) :
    Trace (forLoop idx lim body s₀).prog (some (.inl .head)) (P 0) (some (.inr ())) (P n)
      (n*(c+2)+1) := by
  have h := loop_trace idx lim body s₀ n P Q (fun _ => c) hP hQ hbody
  simpa [Finset.sum_const,Finset.card_range] using h

end HasseCounting.Stack.Loops
