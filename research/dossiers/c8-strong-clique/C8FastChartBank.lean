import C8ShardedAtlas

namespace C8Skeleton

/-- A read-only table with O(log n) kernel lookup on balanced input. The
locations stored at forks are independently verified before soundness. -/
inductive ChartTree where
  | leaf (row : Graph)
  | fork (leftCount : Nat) (a b : ChartTree)

def ChartTree.rows : ChartTree → List Graph
  | .leaf g => [g]
  | .fork _ a b => a.rows ++ b.rows

def ChartTree.valid : ChartTree → Bool
  | .leaf _ => true
  | .fork n a b => (n == a.rows.length) && a.valid && b.valid

def ChartTree.lookup : ChartTree → Nat → Option Graph
  | .leaf g, n => if n = 0 then some g else none
  | .fork count a b, n => if n < count then a.lookup n else b.lookup (n-count)

theorem ChartTree.lookup_eq (t : ChartTree) (ok : t.valid = true) (n : Nat) :
    t.lookup n = t.rows[n]? := by
  induction t generalizing n with
  | leaf g =>
    cases n <;> simp [ChartTree.lookup,ChartTree.rows]
  | fork k a b ihA ihB =>
    simp only [ChartTree.valid, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨r,va⟩,vb⟩ := ok
    subst k
    by_cases h : n < a.rows.length
    · simpa only [ChartTree.lookup,if_pos h,ChartTree.rows,List.getElem?_append_left h] using ihA va n
    · simpa only [ChartTree.lookup,if_neg h,ChartTree.rows,
        List.getElem?_append_right (Nat.le_of_not_gt h)] using ihB vb (n-a.rows.length)

def CompletionCert.checkTree (bank : ChartTree) (g : Graph) (es : List EdgeIndex)
    (cert : CompletionCert) : Bool :=
  match cert, es with
  | .leaf idx perm, [] =>
      match bank.lookup idx with
      | some row => isomorphic g row perm
      | none => false
  | .cycleCut w absent, e :: tail =>
      cycleWitness (addEdge g e) w && absent.checkTree bank g tail
  | .split absent present, e :: tail =>
      absent.checkTree bank g tail && present.checkTree bank (addEdge g e) tail
  | _, _ => false

theorem CompletionCert.checkedTree_sound (bank : ChartTree) (valid : bank.valid = true)
    (g : Graph) (es : List EdgeIndex) (cert : CompletionCert)
    (h : cert.checkTree bank g es = true) : cert.check bank.rows g es = true := by
  induction cert generalizing g es with
  | leaf idx w =>
    cases es with
    | nil =>
      simp only [checkTree, bank.lookup_eq valid idx] at h
      by_cases hi : idx < bank.rows.length
      · rw [List.getElem?_eq_getElem hi] at h
        simp only [CompletionCert.check, Bool.and_eq_true]
        refine ⟨decide_eq_true hi,?_⟩
        simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using h
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at h
        contradiction
    | cons a as => simp [checkTree] at h
  | cycleCut w absent ih =>
    cases es with
    | nil => simp [checkTree] at h
    | cons e tail =>
      simp only [checkTree, Bool.and_eq_true] at h
      simp only [CompletionCert.check, Bool.and_eq_true]
      exact ⟨h.1, ih g tail h.2⟩
  | split absent present ihA ihB =>
    cases es with
    | nil => simp [checkTree] at h
    | cons e tail =>
      simp only [checkTree, Bool.and_eq_true] at h
      simp only [CompletionCert.check, Bool.and_eq_true]
      exact ⟨ihA g tail h.1, ihB (addEdge g e) tail h.2⟩

def acceptTreePacked (bank : ChartTree) (g : Graph) (es : List EdgeIndex)
    (words : List Nat) : Bool :=
  match unpackCompletion es.length words with
  | some (c, []) => c.checkTree bank g es
  | _ => false

theorem certifiedTreePacked (bank : ChartTree) (valid : bank.valid = true)
    (g : Graph) (es : List EdgeIndex) (words : List Nat)
    (h : acceptTreePacked bank g es words = true) : Certifies bank.rows g es := by
  unfold acceptTreePacked at h
  cases ht : unpackCompletion es.length words with
  | none => simp [ht] at h
  | some r =>
    rcases r with ⟨c,rest⟩
    cases rest with
    | nil => exact ⟨c,c.checkedTree_sound bank valid g es (by simpa [ht] using h)⟩
    | cons a as => simp [ht] at h

#print axioms ChartTree.lookup_eq
#print axioms certifiedTreePacked
end C8Skeleton
