import MathProofs.DyadicRank.CandidateArray

/-! A concrete candidate union. The scan keeps the last occurrence of each
identifier and charges one equality comparison per element visited. -/
namespace DyadicRank.Cache
variable {I : Type} [DecidableEq I]

def probe (x : I) : List I → Bool × ℕ
  | [] => (false, 0)
  | y :: ys =>
    if x = y then (true, 1) else
      let t := probe x ys
      (t.1, t.2+1)

theorem probe_spec (x : I) (xs : List I) :
    ((probe x xs).1 = true ↔ x ∈ xs) ∧ (probe x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [probe]
  | cons y ys ih =>
    by_cases h : x = y
    · simp [probe, h]
    · simp [probe, h, ih.1, ih.2]

def uniqueIds : List I → List I × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let t := uniqueIds xs
    let b := probe x t.1
    (if b.1 then t.1 else x :: t.1, t.2+b.2)

theorem unique_spec (xs : List I) :
    (uniqueIds xs).1.Nodup ∧ (uniqueIds xs).1.toFinset = xs.toFinset ∧
    (uniqueIds xs).1.length ≤ xs.length ∧
    2*(uniqueIds xs).2 + xs.length ≤ xs.length^2 := by
  induction xs with
  | nil => simp [uniqueIds]
  | cons x xs ih =>
    obtain ⟨hn, he, hl, hc⟩ := ih
    obtain ⟨hp, hb⟩ := probe_spec x (uniqueIds xs).1
    simp only [uniqueIds, List.length_cons, List.toFinset_cons, hp]
    have hcost : 2*((uniqueIds xs).2 + (probe x (uniqueIds xs).1).2) +
        (xs.length+1) ≤ (xs.length+1)^2 := by nlinarith
    split
    · rename_i h
      have hx : x ∈ xs.toFinset := he ▸ List.mem_toFinset.mpr h
      exact ⟨hn, he.trans (Finset.insert_eq_of_mem hx).symm, by omega, hcost⟩
    · rename_i h
      exact ⟨List.nodup_cons.mpr ⟨h,hn⟩, by simp [he], by simp [hl], hcost⟩

def mergeIds (a b : Array I) : Array I × ℕ :=
  let t := uniqueIds (a.toList ++ b.toList)
  (t.1.toArray, t.2)

theorem merge_spec (a b : Array I) :
    (mergeIds a b).1.toList.Nodup ∧ keys (mergeIds a b).1 = keys a ∪ keys b ∧
    2*(mergeIds a b).2 + (a.size+b.size) ≤ (a.size+b.size)^2 := by
  obtain ⟨hn,he,_,hc⟩ := unique_spec (a.toList ++ b.toList)
  simpa [mergeIds, keys] using And.intro hn (And.intro he hc)

def positions (v : Array I) (h : v.toList.Nodup) : Fin v.size ≃ ↥(keys v) where
  toFun i := ⟨v[i.val], by simp [keys]⟩
  invFun x := ⟨v.toList.idxOf x.val, by
    simpa using List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp x.property)⟩
  left_inv i := by
    apply Fin.ext
    simpa using List.get_idxOf h ⟨i.val, by simp⟩
  right_inv x := by
    apply Subtype.ext
    simpa only [List.get_eq_getElem, Array.getElem_toList] using List.idxOf_get (List.idxOf_lt_length_iff.mpr
      (List.mem_toFinset.mp x.property))

def mergedPositions (a b : Array I) :=
  positions (mergeIds a b).1 (merge_spec a b).1

end DyadicRank.Cache
