import MathProofs.HasseJump.BagGuideAugment

/-! # Budgeted minimum cuts

The stopping threshold is exclusive. Use b+1 rounds to test budget b.
Each successful augmentation decreases all source-shore capacities by
exactly one. Thus no separate decomposition into paths is needed to
certify optimality, including in the presence of antiparallel arcs.
-/

namespace HasseJump.Frontier.Detour.Guide.Flow
open Finset

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Return the minimum shore if affordable, the searches made, and their
total number of arc inspections and discovery unwinds. -/
def run (s d : V) : ℕ → List (V × V) → Option (Finset V) × ℕ × ℕ
  | 0, _ => (none, 0, 0)
  | k+1, es =>
    match walk d (Fintype.card V - 1) {s} es with
    | (.inl T, i) => (some T, 1, i)
    | (.inr (_,r), i) =>
      let (out,j,w) := run s d k r
      (out, j+1, w+i)

omit [Fintype V] in
def Result (s d : V) (k : ℕ) (es : List (V × V)) (j : ℕ) :
    Option (Finset V) → Prop
  | none => j = k ∧ ∀ T : Finset V, s ∈ T → d ∉ T → k ≤ cap T es
  | some S => s ∈ S ∧ d ∉ S ∧ j = cap S es + 1 ∧
      ∀ T : Finset V, s ∈ T → d ∉ T → cap S es ≤ cap T es

omit [Fintype V] in
theorem Result.lift {s d : V} {k j : ℕ} {es r : List (V × V)} {out : Option (Finset V)}
    (h : Result s d k r j out)
    (eq : ∀ T : Finset V, s ∈ T → d ∉ T → cap T es = cap T r + 1) :
    Result s d (k+1) es (j+1) out := by
  cases out with
  | none =>
    obtain ⟨e, low⟩ := h
    exact ⟨congrArg Nat.succ e, fun T a b => by rw [eq T a b]; exact Nat.succ_le_succ (low T a b)⟩
  | some S =>
    obtain ⟨a,b,e,low⟩ := h
    exact ⟨a,b,by rw [eq S a b, e], fun T u v => by
      rw [eq S a b, eq T u v]; exact Nat.succ_le_succ (low T u v)⟩

theorem run_spec (s d : V) (k : ℕ) (es : List (V × V)) :
    Result s d k es (run s d k es).2.1 (run s d k es).1 ∧
    (run s d k es).2.1 ≤ k ∧
    (run s d k es).2.2 ≤ (run s d k es).2.1 * ((Fintype.card V - 1) * (es.length + 1)) := by
  induction k generalizing es with
  | zero => simp [run, Result]
  | succ k ih =>
    have search := walk_spec d (Fintype.card V - 1) {s} es (by rw [card_singleton]; omega)
    rw [run]
    cases e : walk d (Fintype.card V - 1) {s} es with
    | mk step i =>
      rw [e] at search
      obtain ⟨ok, cost⟩ := search
      cases step with
      | inl S =>
        obtain ⟨sub, out, zero⟩ := ok
        refine ⟨⟨sub (mem_singleton_self _), out, by rw [zero], fun T _ _ => ?_⟩,
          Nat.succ_pos _, ?_⟩
        · rw [zero]; exact Nat.zero_le _
        · simpa only [one_mul] using cost
      | inr p =>
        rcases p with ⟨a,r⟩
        obtain ⟨ha, len, potential⟩ := ok
        have eq (T : Finset V) (u : s ∈ T) (v : d ∉ T) : cap T es = cap T r + 1 := by
          simpa [mem_singleton.mp ha, u, v] using potential T
        specialize ih r
        obtain ⟨good, cnt, low⟩ := ih
        refine ⟨good.lift eq, Nat.succ_le_succ cnt, ?_⟩
        rw [len] at low
        dsimp only
        rw [Nat.succ_mul]
        exact Nat.add_le_add low cost

theorem run_cost (s d : V) (k : ℕ) (es : List (V × V)) :
    (run s d k es).2.2 ≤ k * ((Fintype.card V - 1) * (es.length + 1)) :=
  (run_spec s d k es).2.2.trans (Nat.mul_le_mul_right _ (run_spec s d k es).2.1)

end HasseJump.Frontier.Detour.Guide.Flow
