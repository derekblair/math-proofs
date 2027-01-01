import HasseUnaryFlow

/-! Keep an exact clock and its uniform bound on the same run. This lets
the controller proofs retain their stack invariants when a countdown
has a different charge at each iteration. -/
namespace HasseCounting.Stack
variable {K : Type} [DecidableEq K]
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

structure Metered (p : Flow K) (s t : Store K) (ticks limit : ℕ) : Prop where
  run : Runs p s t ticks
  bound : ticks ≤ limit

namespace Metered
variable {p q : Flow K} {s t u v : Store K} {a b m n : ℕ}

theorem fixed (h : Runs p s t a) : Metered p s t a a := ⟨h, le_rfl⟩

theorem bounded (h : Metered p s t a m) : RunsLE p s t m := h.run.le h.bound

theorem seq (x : Metered p s t a m) (y : Metered q t u b n) :
    Metered (.seq p q) s u (a+b) (m+n) :=
  ⟨x.run.seq y.run, Nat.add_le_add x.bound y.bound⟩

theorem congr (x : Metered p s t a m) (endEq : t = u) (ticks : a = b) (le : m ≤ n) :
    Metered p s u b n :=
  ⟨x.run.congr endEq ticks, ticks ▸ x.bound.trans le⟩

theorem loop_of {c : Code K Bool} (k : ℕ) (P Q : ℕ → Store K) (cost : ℕ → ℕ)
    (go : ∀ i < k, execute c (P i) = (some true,Q i))
    (body : ∀ i < k, Metered p (Q i) (P (i+1)) (cost i) m)
    (stop : execute c (P k) = (some false,t)) :
    Metered (.loop c p) (P 0) t ((∑ i ∈ Finset.range k, (cost i + 1)) + 1) (k*(m+1)+1) := by
  refine ⟨Runs.loop_of k P Q cost go (fun i hi => (body i hi).run) stop, ?_⟩
  have le : (∑ i ∈ Finset.range k, (cost i + 1)) ≤ (∑ _i ∈ Finset.range k, (m + 1)) :=
    Finset.sum_le_sum fun i hi =>
      Nat.add_le_add_right (body i (Finset.mem_range.mp hi)).bound 1
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using Nat.add_le_add_right le 1

end Metered

theorem times_const {I I' : K} (hII : I ≠ I') {p : Flow K} (hp : p.Avoids I)
    (hp' : p.Avoids I') (i : ℕ) (S : ℕ → Store K) (b : ℕ)
    (body : ∀ j < i, Runs p (S j) (S (j+1)) b) :
    Runs (times I I' p) ((S 0)[I ↦ unary i][I' ↦ []]) ((S i)[I ↦ unary i][I' ↦ []])
      (i*(b+1)+i+2) := by
  refine (times_runs hII hp hp' i S (fun _ => b) body).congr rfl ?_
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  omega

end HasseCounting.Stack
