import HasseFlow

/-! Check the stack names of a whole flow once, including every branch
and routine entry. The frame rule then applies to any excluded stack. -/
namespace HasseCounting.Stack

variable {K L : Type}

/-- Both possible bits and the empty case must pass the same check. -/
def Code.onStacks (ok : K → Bool) : Code K L → Bool
  | .jump _ | .halt => true
  | .put k _ q => ok k && q.onStacks ok
  | .take k f => ok k && (f none).onStacks ok && (f (some false)).onStacks ok &&
      (f (some true)).onStacks ok

def Flow.onStacks (ok : K → Bool) : Flow K → Bool
  | .nop => true
  | .step c => c.onStacks ok
  | .seq p q => p.onStacks ok && q.onStacks ok
  | .test c p q => c.onStacks ok && p.onStacks ok && q.onStacks ok
  | .loop c p => c.onStacks ok && p.onStacks ok
  | @Flow.call _ S E _ _ r _ k =>
      decide (∀ s : S, (r s).onStacks ok = true) &&
      decide (∀ e : E, (k e).onStacks ok = true)

variable [DecidableEq K] {ok : K → Bool} {A : K}

theorem Code.avoids_of_onStacks (off : ok A = false) (c : Code K L)
    (h : c.onStacks ok = true) : c.avoids A = true := by
  have ne (k : K) (hk : ok k = true) : k ≠ A := by
    intro e
    rw [e, off] at hk
    contradiction
  induction c with
  | jump | halt => rfl
  | put k b q ih =>
    simp only [Code.onStacks, Bool.and_eq_true] at h
    simp only [Code.avoids, Bool.and_eq_true, bne_iff_ne]
    exact ⟨ne k h.1, ih h.2⟩
  | take k f ih =>
    simp only [Code.onStacks, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hk, hn⟩, hf⟩, ht⟩ := h
    simp only [Code.avoids, Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨ne k hk, ih none hn⟩, ih (some false) hf⟩, ih (some true) ht⟩

theorem Flow.avoids_of_onStacks (off : ok A = false) (p : Flow K)
    (h : p.onStacks ok = true) : p.Avoids A := by
  induction p with
  | nop => trivial
  | step c => exact Code.avoids_of_onStacks off c h
  | seq p q ihp ihq =>
    simp only [Flow.onStacks, Bool.and_eq_true] at h
    exact ⟨ihp h.1, ihq h.2⟩
  | test c p q ihp ihq =>
    simp only [Flow.onStacks, Bool.and_eq_true] at h
    exact ⟨Code.avoids_of_onStacks off c h.1.1, ihp h.1.2, ihq h.2⟩
  | loop c p ih =>
    simp only [Flow.onStacks, Bool.and_eq_true] at h
    exact ⟨Code.avoids_of_onStacks off c h.1, ih h.2⟩
  | @call S E _ _ r s k ih =>
    simp only [Flow.onStacks, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun i => Code.avoids_of_onStacks off (r i) (h.1 i), fun e => ih e (h.2 e)⟩

/-- An observer can discard the entire complement of the support.
Frame one register at a time, retaining the final supported contents
as well as the clock. -/
theorem Runs.onStacks [Fintype K] {p : Flow K} {s t : Store K} {n : ℕ}
    (run : Runs p s t n) (support : p.onStacks ok = true) (u : Store K)
    (same : ∀ i, ok i = true → u i = s i) :
    ∃ v, Runs p u v n ∧ ∀ i, ok i = true → v i = t i := by
  have changeOn (f : Finset K) : ∀ y : Store K,
      (∀ i, i ∉ f → y i = s i) → (∀ i, ok i = true → y i = s i) →
      ∃ v, Runs p y v n ∧ ∀ i, ok i = true → v i = t i := by
    induction f using Finset.induction_on with
    | empty =>
      intro y outside _
      have eq : y = s := funext fun i => outside i (by simp)
      rw [eq]
      exact ⟨t, run, fun _ _ => rfl⟩
    | @insert a f _ ih =>
      intro y outside agree
      by_cases ha : ok a = true
      · refine ih y (fun i hi => ?_) agree
        by_cases e : i = a
        · subst i
          exact agree a ha
        · exact outside i (by simp [hi, e])
      have off : ok a = false := by
        cases h : ok a with
        | false => rfl
        | true => exact (ha h).elim
      have keep (i : K) (hi : ok i = true) : i ≠ a := fun e => ha (e ▸ hi)
      obtain ⟨v, steps, final⟩ := ih (Function.update y a (s a)) (by
        intro i hi
        by_cases e : i = a
        · subst i
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne e]
          exact outside i (by simp [hi, e]))
        (fun i hi => (Function.update_of_ne (keep i hi) _ _).trans (agree i hi))
      have framed := (steps.frame (Flow.avoids_of_onStacks off p support) (y a)).1
      rw [Function.update_idem, Function.update_eq_self] at framed
      refine ⟨_, framed, fun i hi => ?_⟩
      rw [Function.update_of_ne (keep i hi), final i hi]
  exact changeOn Finset.univ u (by simp) same

end HasseCounting.Stack
