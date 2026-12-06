import C8MatchingBound

namespace C8Skeleton

def Certifies (bank : List Graph) (g : Graph) (es : List EdgeIndex) : Prop :=
  ∃ c : CompletionCert, c.check bank g es = true

theorem certifiedCycle {bank g e es} (w : Nat)
    (h : cycleWitness (addEdge g e) w = true)
    (a : Certifies bank g es) : Certifies bank g (e::es) := by
  obtain ⟨c,hc⟩ := a
  exact ⟨.cycleCut w c, by simpa [CompletionCert.check, h] using hc⟩

theorem certifiedSplit {bank g e es}
    (a : Certifies bank g es) (b : Certifies bank (addEdge g e) es) :
    Certifies bank g (e::es) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  exact ⟨.split c d, by simp [CompletionCert.check,hc,hd]⟩

def acceptPackedFor (bank : List Graph) (g : Graph) (es : List EdgeIndex)
    (words : List Nat) : Bool :=
  match unpackCompletion es.length words with
  | some (c, []) => c.check bank g es
  | _ => false

theorem certifiedPacked (bank : List Graph) (g : Graph)
    (es : List EdgeIndex) (words : List Nat)
    (h : acceptPackedFor bank g es words = true) : Certifies bank g es := by
  unfold acceptPackedFor at h
  cases ht : unpackCompletion es.length words with
  | none => simp [ht] at h
  | some r =>
    rcases r with ⟨c,rest⟩
    cases rest with
    | nil => exact ⟨c, by simpa [ht] using h⟩
    | cons => simp [ht] at h

#print axioms certifiedPacked
#print axioms certifiedSplit
#print axioms certifiedCycle
end C8Skeleton
