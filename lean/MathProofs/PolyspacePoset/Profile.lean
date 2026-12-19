import MathProofs.PolyspacePoset.Capacity

/-! A depth-first allocation model. An instrumented call returns the original
value, its candidate count, and its peak reservation. Sibling regions and
the regions for successive ideals are reused. The parent's reservation
includes both result buffers while the children are running. -/

namespace PolyspacePoset

open Finset

variable {α β γ : Type} [DecidableEq α]

theorem scan_map (f : β → γ) (step : Finset α → β → β) (step' : Finset α → γ → γ)
    (h : ∀ L b, f (step L b) = step' L (f b)) (ys : List α) (S : Finset α) (b : β) :
    f (scan step ys S b) = scan step' ys S (f b) := by
  induction ys generalizing S b with
  | nil => exact h S b
  | cons y ys ih => rw [scan,scan,ih,ih]

theorem scan_invariant {Q : Finset α} (P : β → Prop) (step : Finset α → β → β)
    (h : ∀ L, L ⊆ Q → ∀ b, P b → P (step L b))
    {ys : List α} (hy : ys.toFinset ⊆ Q) {S : Finset α} (hs : S ⊆ Q)
    {b : β} (hb : P b) : P (scan step ys S b) := by
  induction ys generalizing S b with
  | nil => exact h S hs b hb
  | cons y ys ih =>
    rw [List.toFinset_cons,insert_subset_iff] at hy
    rw [scan]
    exact ih hy.2 (insert_subset hy.1 hs) (ih hy.2 hs hb)

variable [PartialOrder α] [DecidableLT α]

theorem sweep_map (xs : List α) (Q : Finset α) (d : ℕ) (f : β → γ)
    (step : Finset α → β → β) (step' : Finset α → γ → γ)
    (h : ∀ L b, f (step L b) = step' L (f b)) (b : β) :
    f (sweep xs Q d step b) = sweep xs Q d step' (f b) := by
  unfold sweep
  apply scan_map
  intro L a
  split <;> simp_all only

theorem sweep_invariant (xs : List α) (Q : Finset α) (d : ℕ) (P : β → Prop)
    (step : Finset α → β → β)
    (h : ∀ L, Ideal Q L d → ∀ b, P b → P (step L b))
    {b : β} (hb : P b) : P (sweep xs Q d step b) := by
  apply scan_invariant (Q := Q) P _ _ _ (empty_subset _) hb
  · intro L hs a ha
    split
    next ht => exact h L ⟨hs,ht.1,ht.2⟩ a ha
    next => exact ha
  · intro y hy
    simpa using (List.mem_filter.mp (List.mem_toFinset.mp hy)).2

/-- A fixed-width slot can hold the product of four independently
computed factors, each bounded by limit n, with space for a carry. -/
def field (n : ℕ) := 4*(n+n*n+1)+2

theorem field_capacity (n : ℕ) : limit n ^ 4 + limit n ^ 4 < 2^field n := by
  rw [← two_mul,limit,← pow_mul,← pow_succ',field]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- A frame reserves four grids (old, new, left, right), two rolling
insertion layers, Pascal and factorial scratch, the iterator stack of
masks, and scalar registers. A grid record has four key fields and a count.
The ambient input has n distinct labels numbered from zero. -/
def frameBits (n : ℕ) : ℕ :=
  (4 * 5 * (n+1)^4 + 2 * 4 * (2*n+1)^3 + 3*(n+1)^2 +
    (n+1)*(n+2) + 64*(n+1)) * field n

/-- The order matrix, outer iterator, endpoint vectors, histogram and
an outer frame for the tag joins. -/
def outerBits (n : ℕ) : ℕ :=
  n*n + (4*(n+1)^2 + n+1)*field n + (2*n+1)*frameBits n

def measured (r : Rules α) (frame : ℕ) : Rules α where
  State A := r.State A × ℕ × ℕ
  emptyCore Q A := (r.emptyCore Q A, 2^Q.card, frame)
  oneCore Q A := (r.oneCore Q A, 2^Q.card, frame)
  start Q A := (r.start Q A, 2^Q.card, frame)
  join Q A L l t a :=
    (r.join Q A L l.1 t.1 a.1, a.2.1 + (l.2.1 + t.2.1),
      max a.2.2 (frame + max l.2.2 t.2.2))

theorem measured_spec (r : Rules α) (frame : ℕ) (xs : List α) (fuel : ℕ) (Q A : Finset α) :
    let v := walk (measured r frame) xs fuel Q A
    v.1 = walk r xs fuel Q A ∧ v.2.1 = work xs fuel Q A ∧
    v.2.2 ≤ (Q.card+1) * frame := by
  induction fuel generalizing Q A with
  | zero =>
    refine ⟨rfl,rfl,?_⟩
    change frame ≤ _
    rw [Nat.succ_mul]
    omega
  | succ fuel ih =>
    dsimp only [work]
    simp only [walk.eq_2]
    by_cases h0 : Q.card = 0
    · simp [h0,measured,charging]
    by_cases h1 : Q.card = 1
    · simp [h1,measured,charging]; omega
    simp only [ite_eq_right h0,ite_eq_right h1]
    refine ⟨?_,?_,?_⟩
    · apply sweep_map xs Q _ (fun a : r.State A × ℕ × ℕ => a.1)
      intro L b
      let E := early (Q \ L) A
      exact congrArg₂ (fun x y => r.join Q A L x y b.1)
        (ih L E).1 (ih (Q \ L) (A \ E)).1
    · apply sweep_map xs Q _ (fun a : r.State A × ℕ × ℕ => a.2.1)
      intro L b
      let E := early (Q \ L) A
      exact congrArg₂ (fun x y => b.2.1 + (x+y))
        (ih L E).2.1 (ih (Q \ L) (A \ E)).2.1
    · apply sweep_invariant xs Q _ (fun a : r.State A × ℕ × ℕ => a.2.2 ≤ (Q.card+1)*frame)
      · intro L hl a ha
        have size := hl.size
        have bal := hl.balance
        apply max_le ha
        rw [Nat.succ_mul, Nat.add_comm (Q.card * frame)]
        apply Nat.add_le_add_left
        exact max_le ((ih _ _).2.2.trans (Nat.mul_le_mul_right _ (by omega)))
          ((ih _ _).2.2.trans (Nat.mul_le_mul_right _ (by omega)))
      · change frame ≤ _
        rw [Nat.succ_mul]
        omega

theorem bin_profile {xs : List α} {Q A : Finset α} {n : ℕ}
    (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (f : Family Q A) (hs : Q.card + A.card ≤ n) :
    let v := walk (measured binRules (frameBits n)) xs Q.card Q A
    readBins Q A v.1 = scores Q A ∧ v.2.1 = work xs Q.card Q A ∧
    v.2.2 ≤ (n+1)*frameBits n ∧ (domain Q A).card ≤ (n+1)^4 := by
  have h := measured_spec binRules (frameBits n) xs Q.card Q A
  refine ⟨?_,h.2.1,h.2.2.trans (Nat.mul_le_mul_right _ (by omega)),grid_card hs⟩
  rw [h.1]
  exact bins_correct hn hq f

end PolyspacePoset
