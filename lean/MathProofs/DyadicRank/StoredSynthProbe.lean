import MathProofs.DyadicRank.StoredSynthAlphabet

/-! A short-circuiting traversal. The counter measures the sum
of leaf test charges, with no fee for control or storage. -/
namespace DyadicRank.StoredSynth
variable {I J : Type} {B : ℕ}

abbrev Trial (J : Type) := Option J × ℕ

def probe (f : I → Trial J) : List I → Trial J
  | [] => (none,0)
  | i :: is =>
    let t := f i
    match t.1 with
    | some x => (some x,t.2)
    | none =>
      let v := probe f is
      (v.1,t.2+v.2)

theorem probe_some (f : I → Trial J) (is : List I) {x : J}
    (h : (probe f is).1 = some x) : ∃ i ∈ is, (f i).1 = some x := by
  induction is with
  | nil => simp [probe] at h
  | cons i is ih =>
    cases e : (f i).1 with
    | none =>
      simp only [probe,e] at h
      obtain ⟨j,hj,he⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,he⟩
    | some y =>
      simp only [probe,e,Option.some.injEq] at h
      exact ⟨i,List.mem_cons_self,e.trans (congrArg some h)⟩

theorem probe_none (f : I → Trial J) (is : List I) (h : (probe f is).1 = none) :
    ∀ i ∈ is, (f i).1 = none := by
  induction is with
  | nil => simp
  | cons i is ih =>
    cases e : (f i).1 with
    | some y => simp [probe,e] at h
    | none =>
      simp only [probe,e] at h
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact e
      · exact ih h _ hj

theorem probe_bound (f : I → Trial J) (is : List I) (h : ∀ i, (f i).2 ≤ B) :
    (probe f is).2 ≤ is.length*B := by
  induction is with
  | nil => simp [probe]
  | cons i is ih =>
    have hi := h i
    cases e : (f i).1 <;> simp only [probe,e,List.length_cons,Nat.succ_mul] <;> omega

end DyadicRank.StoredSynth
