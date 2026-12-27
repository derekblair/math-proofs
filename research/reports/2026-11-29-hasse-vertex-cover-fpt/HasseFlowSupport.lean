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

end HasseCounting.Stack
