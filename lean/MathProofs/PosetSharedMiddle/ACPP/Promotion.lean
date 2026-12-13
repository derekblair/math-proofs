import MathProofs.PosetSharedMiddle.ACPP.Swap

/-!
# Promotion along a run of a linear extension

Schützenberger's promotion, in its bubble form and restricted to a run of consecutive
positions: an element `c` is carried to the right, one place at a time. At each step let `f`
be the element just after the carried one: if `c < f`, then `f` becomes the carried element
and nothing moves; otherwise `c` and `f` are incomparable and are exchanged
(`LinExt.swapAdj`). After `k` steps the carried element sits `k` places to the right of the
start (`PromSteps.pos`), above the element carried first (`PromSteps.le`), and every position
outside the run is unchanged (`PromSteps.fix_lt`, `PromSteps.fix_gt`).

Each step can be undone: afterwards the carried element `d` and the element `e` just before it
satisfy `e < d` if the carried element changed and `e ∥ d` if two elements were exchanged. So
`k` steps of promotion are injective (`PromSteps.inj`). `Lemma23.lean` uses this injection to
prove the inequality `a_{i+1} ≤ a_i + a_{i+2}` of Kahn and Saks.
-/

namespace PosetSharedMiddle

universe u

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- `PromSteps k L c M d`: `k` steps of promotion, started in `L` with `c` carried, end in `M`
with `d` carried. -/
inductive PromSteps : ℕ → LinExt α → α → LinExt α → α → Prop
  /-- No step. -/
  | zero (L : LinExt α) (c : α) : PromSteps 0 L c L c
  /-- The element `f` just after `c` lies above `c`: `f` becomes the carried element. -/
  | switch {k : ℕ} {L M : LinExt α} {c d : α} (f : α) (hf : (L.1 f : ℕ) = L.1 c + 1)
      (hcf : c < f) (h : PromSteps k L f M d) : PromSteps (k + 1) L c M d
  /-- The element `f` just after `c` is incomparable to `c`: they are exchanged. -/
  | pass {k : ℕ} {L M : LinExt α} {c d : α} (f : α) (hcf : Incomp c f)
      (hf : (L.1 f : ℕ) = L.1 c + 1) (h : PromSteps k (L.swapAdj hcf hf) c M d) :
      PromSteps (k + 1) L c M d

namespace PromSteps

variable {k : ℕ} {L M : LinExt α} {c d : α}

/-- The carried element ends `k` places to the right of the start. -/
theorem pos (h : PromSteps k L c M d) : (M.1 d : ℕ) = L.1 c + k := by
  induction h with
  | zero => rfl
  | switch f hf hcf h ih => omega
  | pass f hcf hf h ih =>
    have := (LinExt.swapAdj_val _ hcf hf).1
    omega

/-- The carried element only goes up. -/
theorem le (h : PromSteps k L c M d) : c ≤ d := by
  induction h with
  | zero => exact le_rfl
  | switch f hf hcf h ih => exact hcf.le.trans ih
  | pass f hcf hf h ih => exact ih

/-- The positions before the start are unchanged. -/
theorem fix_lt (h : PromSteps k L c M d) :
    ∀ w, (L.1 w : ℕ) < L.1 c → (M.1 w : ℕ) = L.1 w := by
  induction h with
  | zero => exact fun _ _ => rfl
  | switch f hf hcf h ih => exact fun w hw => ih w (by omega)
  | @pass k L M c d f hcf hf h ih =>
    intro w hw
    obtain ⟨h1, -, h3⟩ := LinExt.swapAdj_val _ hcf hf
    have hwc : w ≠ c := fun e => by rw [e] at hw; omega
    have hwf : w ≠ f := fun e => by rw [e] at hw; omega
    rw [ih w (by rw [h3 w hwc hwf, h1]; omega), h3 w hwc hwf]

/-- The positions after the end are unchanged. -/
theorem fix_gt (h : PromSteps k L c M d) :
    ∀ w, (L.1 c : ℕ) + k < L.1 w → (M.1 w : ℕ) = L.1 w := by
  induction h with
  | zero => exact fun _ _ => rfl
  | switch f hf hcf h ih => exact fun w hw => ih w (by omega)
  | @pass k L M c d f hcf hf h ih =>
    intro w hw
    obtain ⟨h1, -, h3⟩ := LinExt.swapAdj_val _ hcf hf
    have hwc : w ≠ c := fun e => by rw [e] at hw; omega
    have hwf : w ≠ f := fun e => by rw [e] at hw; omega
    rw [ih w (by rw [h3 w hwc hwf, h1]; omega), h3 w hwc hwf]

/-- An element of `M` before the start was there in `L` too. -/
theorem fix_lt' (h : PromSteps k L c M d) {w : α} (hw : (M.1 w : ℕ) < L.1 c) :
    (L.1 w : ℕ) = M.1 w := by
  obtain ⟨w', hw'⟩ : ∃ w', L.1 w' = M.1 w := ⟨L.1.symm (M.1 w), Equiv.apply_symm_apply _ _⟩
  have h1 := h.fix_lt w' (by rw [hw']; exact hw)
  have hww : w' = w := M.1.injective (Fin.ext (by rw [h1, hw']))
  subst hww
  rw [hw']

/-- Promotion runs for `k` steps as long as the run stays inside the linear extension. -/
theorem exists_of_lt (k : ℕ) :
    ∀ (L : LinExt α) (c : α), (L.1 c : ℕ) + k < Fintype.card α → ∃ M d, PromSteps k L c M d := by
  induction k with
  | zero => exact fun L c _ => ⟨L, c, .zero L c⟩
  | succ k ih =>
    intro L c hk
    obtain ⟨f, hf⟩ : ∃ f, (L.1 f : ℕ) = L.1 c + 1 :=
      ⟨L.1.symm ⟨L.1 c + 1, by omega⟩, by rw [Equiv.apply_symm_apply]⟩
    by_cases hcf : c < f
    · obtain ⟨M, d, h⟩ := ih L f (by omega)
      exact ⟨M, d, .switch f hf hcf h⟩
    · have hinc : Incomp c f := by
        refine ⟨fun hle => hcf (lt_of_le_of_ne hle fun e => ?_), fun hle => ?_⟩
        · rw [e] at hf
          omega
        · have : (L.1 f : ℕ) ≤ L.1 c := L.2.monotone hle
          omega
      obtain ⟨M, d, h⟩ := ih (L.swapAdj hinc hf) c
        (by rw [(LinExt.swapAdj_val L hinc hf).1]; omega)
      exact ⟨M, d, .pass f hinc hf h⟩

/-- **Promotion is injective**: the end of a promotion determines its start, among starts at
the same position. -/
theorem inj (k : ℕ) : ∀ {L₁ L₂ M : LinExt α} {c₁ c₂ d₁ d₂ : α},
    PromSteps k L₁ c₁ M d₁ → PromSteps k L₂ c₂ M d₂ → (L₁.1 c₁ : ℕ) = L₂.1 c₂ →
      L₁ = L₂ ∧ c₁ = c₂ := by
  induction k with
  | zero =>
    intro L₁ L₂ M c₁ c₂ d₁ d₂ h₁ h₂ hc
    cases h₁
    cases h₂
    exact ⟨rfl, L₁.1.injective (Fin.ext hc)⟩
  | succ k ih =>
    intro L₁ L₂ M c₁ c₂ d₁ d₂ h₁ h₂ hc
    cases h₁ with
    | switch f₁ hf₁ hcf₁ h₁ =>
      cases h₂ with
      | switch f₂ hf₂ hcf₂ h₂ =>
        obtain ⟨rfl, -⟩ := ih h₁ h₂ (by omega)
        exact ⟨rfl, L₁.1.injective (Fin.ext hc)⟩
      | pass f₂ hcf₂ hf₂ h₂ =>
        -- After the step, `L₁ = swap L₂` carries `f₁ = c₂`; then `f₂ = c₁ < f₁ = c₂`,
        -- contradicting `c₂ ∥ f₂`.
        obtain ⟨_, h2, -⟩ := LinExt.swapAdj_val L₂ hcf₂ hf₂
        obtain ⟨hL, hfc⟩ := ih h₁ h₂ (by rw [(LinExt.swapAdj_val L₂ hcf₂ hf₂).1]; omega)
        have h3 : (L₁.1 f₂ : ℕ) = L₁.1 c₁ := by rw [hc, hL]; exact h2
        have hf₂c : f₂ = c₁ := L₁.1.injective (Fin.ext h3)
        exact absurd (by rw [hf₂c, ← hfc]; exact hcf₁.le) hcf₂.2
    | pass f₁ hcf₁ hf₁ h₁ =>
      cases h₂ with
      | switch f₂ hf₂ hcf₂ h₂ =>
        obtain ⟨_, h2, -⟩ := LinExt.swapAdj_val L₁ hcf₁ hf₁
        obtain ⟨hL, hcf⟩ := ih h₁ h₂ (by rw [(LinExt.swapAdj_val L₁ hcf₁ hf₁).1]; omega)
        have h3 : (L₂.1 f₁ : ℕ) = L₂.1 c₂ := by rw [← hc, ← hL]; exact h2
        have hf₁c : f₁ = c₂ := L₂.1.injective (Fin.ext h3)
        exact absurd (by rw [hf₁c, hcf]; exact hcf₂.le) hcf₁.2
      | pass f₂ hcf₂ hf₂ h₂ =>
        obtain ⟨hL, rfl⟩ := ih h₁ h₂ (by
          rw [(LinExt.swapAdj_val L₁ hcf₁ hf₁).1, (LinExt.swapAdj_val L₂ hcf₂ hf₂).1]; omega)
        exact ⟨LinExt.eq_of_swapAdj_eq_left hcf₁ hcf₂ hf₁ hf₂ hL, rfl⟩

end PromSteps

end PosetSharedMiddle
