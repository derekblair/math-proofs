import MathProofs.DyadicRank.StoredSynthProbe

/-! Search one length in depth-first order. Partial programs are
represented by the test continuation. Do not construct a list of
all words of the prescribed length. -/
namespace DyadicRank.StoredSynth
variable {I : Type} {c : List I}

def prepend (i : I) (z : Trial (List I)) : Trial (List I) :=
  (z.1.map (i :: ·),z.2)

def words (a : List I) : ℕ → (List I → Bool) → Trial (List I)
  | 0, f => (if f [] then some [] else none,1)
  | m+1, f => probe (fun i => prepend i (words a m (fun u => f (i :: u)))) a

theorem words_some (a : List I) (m : ℕ) (f : List I → Bool)
    (h : (words a m f).1 = some c) :
    c.length = m ∧ (∀ i ∈ c, i ∈ a) ∧ f c = true := by
  induction m generalizing c f with
  | zero =>
    by_cases e : f [] = true
    · simp only [words,e,ite_true,Option.some.injEq] at h
      subst c
      exact ⟨rfl,by simp,e⟩
    · simp [words,e] at h
  | succ m ih =>
    rw [words] at h
    obtain ⟨i,hi,he⟩ := probe_some _ _ h
    simp only [prepend,Option.map_eq_some_iff] at he
    obtain ⟨u,hu,rfl⟩ := he
    obtain ⟨hl,hc,hf⟩ := ih (c := u) (f := fun w => f (i :: w)) hu
    refine ⟨congrArg Nat.succ hl,?_,hf⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hi
    · exact hc j hj

theorem words_none (a : List I) (m : ℕ) (f : List I → Bool)
    (h : (words a m f).1 = none) (hl : c.length = m)
    (hc : ∀ i ∈ c, i ∈ a) : f c ≠ true := by
  induction m generalizing c f with
  | zero =>
    have he : c = [] := List.length_eq_zero_iff.mp hl
    subst c
    intro ht
    simp [words,ht] at h
  | succ m ih =>
    cases c with
    | nil => simp at hl
    | cons i u =>
      rw [words] at h
      have he := probe_none _ _ h i (hc i List.mem_cons_self)
      simp only [prepend,Option.map_eq_none_iff] at he
      exact ih (c := u) (f := fun w => f (i :: w)) he (Nat.succ.inj hl) (fun j hj => hc j (List.mem_cons_of_mem _ hj))

theorem words_bound (a : List I) (m : ℕ) (f : List I → Bool) :
    (words a m f).2 ≤ a.length^m := by
  induction m generalizing f with
  | zero => simp [words]
  | succ m ih =>
    rw [words,pow_succ']
    exact probe_bound _ _ (fun i => ih (fun u => f (i :: u)))

end DyadicRank.StoredSynth
