import MathProofs.ATSPCore.RecognizeBits

/-! Single use of a recovered mask. The optimizer pays only on success,
and the search stack is dead by the time the optimizer starts. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset
open scoped Classical
variable {V I : Type} [Fintype V] {b L m : ℕ}

def resume (r : Run (Option (Mask V))) (f : Mask V → Run (Option ℤ)) :=
  r.seq (Fintype.card V+1) fun z =>
    match z with
    | none => ⟨none,1,1⟩
    | some s => (f s).pre 1 0

/-- The continuation contract is needed only on successful cores.
The input labels and all their original prices are unchanged. -/
theorem compose_search [Fintype I] {a : Instance V I b} {r : Run (Option (Mask V))} {t p u q : ℕ}
    (h : SearchAnswer a L m r.value) (rt : r.ticks ≤ t) (rp : r.peak ≤ p)
    (f : Mask V → Run (Option ℤ))
    (ok : ∀ S, Fits (a.N.Admits a.w L) univ m S →
      (f (vector S)).value = dispatch a.N a.w S L (a.N.low a.w) a.w ∧
        (f (vector S)).ticks ≤ u ∧ (f (vector S)).peak ≤ q) :
    let z := resume r f
    (if ∃ S, Fits (a.N.Admits a.w L) univ m S then Answer a.w z.value else z.value = none) ∧
    z.ticks ≤ t+1+u ∧ z.peak ≤ max p (Fintype.card V+1+max 1 q) ∧
    (r.value = none → z.ticks = r.ticks+1) := by
  have g := after_search h
  dsimp only [resume,Run.seq]
  cases e : r.value with
  | none =>
    rw [e] at g
    dsimp only
    exact ⟨g,by omega,by omega,fun _ => rfl⟩
  | some s =>
    rw [e] at h g
    obtain ⟨S,rfl,hs⟩ := h
    obtain ⟨he,ht,hp⟩ := ok _ hs
    simp only [optimizeAfter,Option.bind_some,unpack] at g
    simp only [Run.pre,he,Nat.zero_add]
    exact ⟨g,by omega,by omega,by simp⟩

end ATSPCore.Circuit
