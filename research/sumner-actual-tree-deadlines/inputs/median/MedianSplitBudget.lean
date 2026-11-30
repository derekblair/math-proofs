import MedianIndexedAllocation
import MedianOrderCore

namespace SumnerMedian
set_option linter.unusedSectionVars false

variable {P I V : Type*} [DecidableEq V]

def Deadline (size need distance : I → ℕ) (outerLength spent : ℕ) : List I → Prop
  | [] => True
  | i :: is => 2 * (spent + need i) + distance i ≤ outerLength + 1 ∧
      Deadline size need distance outerLength (spent + size i) is

theorem deadlineToBudget (pool : I → Finset V) (size need distance : I → ℕ)
    (outerLength spent : ℕ) (order : List I)
    (dead : Deadline size need distance outerLength spent order)
    (capacities : ∀ i ∈ order, ∀ u : ℕ, 2*(u+need i)+distance i ≤ outerLength+1 →
      u+need i ≤ (pool i).card) :
    IndexBudget pool need size spent order := by
  induction order generalizing spent with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨a,b⟩ := dead
    exact ⟨capacities i (by simp) spent a,
      ih (spent+size i) b (by intro j hj; exact capacities j (by simp [hj]))⟩

theorem forwardCount_le (arc : V → V → Bool) (v : V) (l : List V) :
    vs arc v l ≤ l.length := by
  rw [← filter_forward_length]
  exact List.length_filter_le _ _

theorem backwardCount_le (arc : V → V → Bool) (v : V) (l : List V) :
    sv arc l v ≤ l.length := by
  rw [← filter_backward_length]
  exact List.length_filter_le _ _

theorem rightStemCapacity (arc : V → V → Bool) (hs left mid right r : List V)
    (v : V) (split : hs = left ++ (v :: (mid ++ right)) ++ r)
    (opt : ∀ u, hs.Perm u → score arc u ≤ score arc hs)
    (outNodup : right.Nodup)
    (orient : ∀ x ∈ mid ++ right, arc x v = !(arc v x))
    (used need : ℕ) (dead : 2*(used+need)+mid.length ≤ right.length+1) :
    used+need ≤ (StemPool arc right.toFinset .outward v).card := by
  have h := hostRightBudget arc left mid right r v orient (split ▸ opt) used need
    (by have := forwardCount_le arc v mid; omega)
  have e : (StemPool arc right.toFinset .outward v) = (right.filter (arc v)).toFinset := by
    ext y
    simp [StemPool]
  rw [e,forwardPoolCard arc v right outNodup]
  exact h

theorem leftStemCapacity (arc : V → V → Bool) (hs l left mid right : List V)
    (v : V) (split : hs = l ++ ((left ++ mid) ++ [v]) ++ right)
    (opt : ∀ u, hs.Perm u → score arc u ≤ score arc hs)
    (outNodup : left.Nodup)
    (orient : ∀ x ∈ left ++ mid, arc x v = !(arc v x))
    (used need : ℕ) (dead : 2*(used+need)+mid.length ≤ left.length+1) :
    used+need ≤ (StemPool arc left.toFinset .inward v).card := by
  have h := hostLeftBudget arc l left mid right v orient (split ▸ opt) used need
    (by have := backwardCount_le arc v mid; omega)
  have e : (StemPool arc left.toFinset .inward v) =
      (left.filter (fun x => arc x v)).toFinset := by
    ext y
    simp [StemPool]
  rw [e,backwardPoolCard arc v left outNodup]
  exact h

#print axioms deadlineToBudget
#print axioms rightStemCapacity
#print axioms leftStemCapacity
end SumnerMedian
