import HasseFlow

/-! Compare two executions which agree on the stores between calls.
For each distinguished call we know a lower bound on its first duration
and the exact extra time in the second execution. All other durations
can be left existential, including the costs of rejected loop passes. -/
namespace HasseCounting.Stack

variable {K L : Type} [DecidableEq K]

/-- A terminated trace fixes its final store even when its length is omitted. -/
theorem Trace.same_end {P : Program K L} {l : Option L} {s t u : Store K} {a b : ℕ}
    (left : Trace P l s none t a) (right : Trace P l s none u b) : t = u := by
  induction a generalizing l s b with
  | zero =>
    cases left
    cases right
    rfl
  | succ a ih =>
    cases left with
    | step e tail =>
      cases right with
      | step f rest =>
        rw [e] at f
        cases f
        exact ih tail rest

/-- Give the flow a fresh exit label with a single halt instruction. -/
theorem Runs.same_end {p : Flow K} {s t u : Store K} {a b : ℕ}
    (left : Runs p s t a) (right : Runs p s u b) : t = u := by
  let P : Program K (Option p.Lbl) := fun
    | none => .halt
    | some x => p.code some none x
  have place : Placed P p some none := fun _ => rfl
  have stop (v : Store K) : Trace P (some none) v none v 1 := .step rfl .refl
  exact ((left.trace place).append (stop t)).same_end ((right.trace place).append (stop u))

theorem RunsLE.splitSeq {p q : Flow K} {s t : Store K} {b : ℕ}
    (run : RunsLE (.seq p q) s t b) :
    ∃ u, RunsLE p s u b ∧ RunsLE q u t b := by
  obtain ⟨_, bound, steps⟩ := run
  cases steps with
  | seq left right => exact ⟨_, left.le (by omega), right.le (by omega)⟩

def Compared (floor extra : ℕ) (p q : Flow K) (s t : Store K) (calls : ℕ) : Prop :=
  ∃ a, calls * floor ≤ a ∧ Runs p s t a ∧ Runs q s t (a + calls * extra)

namespace Compared
variable {floor extra calls b : ℕ} {p q r : Flow K} {s t u : Store K}

theorem single {a : ℕ} (lo : floor ≤ a) (left : Runs p s t a) (right : Runs q s t (a+extra)) :
    Compared floor extra p q s t 1 := by
  unfold Compared
  rw [one_mul, one_mul]
  exact ⟨a, lo, left, right⟩

theorem prepend (h : Compared floor extra p q t u calls) (first : RunsLE r s t b) :
    Compared floor extra (.seq r p) (.seq r q) s u calls := by
  obtain ⟨a, lo, left, right⟩ := h
  obtain ⟨c, _, pre⟩ := first
  exact ⟨c+a, by omega, pre.seq left, (pre.seq right).congr rfl (by omega)⟩

theorem append (h : Compared floor extra p q s t calls) (last : RunsLE r t u b) :
    Compared floor extra (.seq p r) (.seq q r) s u calls := by
  obtain ⟨a, lo, left, right⟩ := h
  obtain ⟨c, _, post⟩ := last
  exact ⟨a+c, by omega, left.seq post, (right.seq post).congr rfl (by omega)⟩

/-- Reuse a suffix of the original run. Its starting store is forced by
the common endpoint, so its exact duration cancels in the difference. -/
theorem extend (h : Compared floor extra p q s t calls) (whole : RunsLE (.seq p r) s u b) :
    Compared floor extra (.seq p r) (.seq q r) s u calls := by
  obtain ⟨v, ⟨_, _, first⟩, last⟩ := whole.splitSeq
  obtain ⟨a, lo, left, right⟩ := h
  rw [first.same_end left] at last
  exact append ⟨a, lo, left, right⟩ last

theorem within {pre post : Flow K} {v : Store K} {c : ℕ}
    (h : Compared floor extra p q t u calls) (first : RunsLE pre s t c)
    (whole : RunsLE (.seq pre (.seq p post)) s v b) :
    Compared floor extra (.seq pre (.seq p post)) (.seq pre (.seq q post)) s v calls := by
  obtain ⟨_, ⟨_, _, start⟩, rest⟩ := whole.splitSeq
  obtain ⟨_, bound, run⟩ := first
  rw [start.same_end run] at rest
  exact (h.extend rest).prepend (run.le bound)

/-- Both executions take the same tests, including the last failed test.
The body costs need not be constant or even computable. -/
theorem loop_of {c : Code K Bool} (n : ℕ) (P Q : ℕ → Store K) (visits : ℕ → ℕ)
    {T : Store K}
    (go : ∀ i < n, execute c (P i) = (some true, Q i))
    (body : ∀ i < n, Compared floor extra p q (Q i) (P (i+1)) (visits i))
    (stop : execute c (P n) = (some false, T)) :
    Compared floor extra (.loop c p) (.loop c q) (P 0) T (∑ i ∈ Finset.range n, visits i) := by
  classical
  unfold Compared at body
  choose cost lo left right using body
  let f (i : ℕ) := if h : i < n then cost i h else 0
  have a := Runs.loop_of n P Q f go (fun i hi => by simpa [f, hi] using left i hi) stop
  have d := Runs.loop_of n P Q (fun i => f i + visits i * extra) go
    (fun i hi => by simpa [f, hi] using right i hi) stop
  refine ⟨_, ?_, a, d.congr rfl ?_⟩
  · rw [Finset.sum_mul]
    refine (Finset.sum_le_sum ?_).trans (Nat.le_succ _)
    intro i hi
    have lt := Finset.mem_range.mp hi
    simp only [f, lt, dite_true]
    exact (lo i lt).trans (Nat.le_succ _)
  · simp only [Finset.sum_add_distrib, Finset.sum_mul]
    omega

end Compared
end HasseCounting.Stack
