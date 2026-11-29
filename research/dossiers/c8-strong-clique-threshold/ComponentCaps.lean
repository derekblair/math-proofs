import Lean
namespace C8Component
def cap (n : Nat) : Nat := ([0, 3, 10, 21, 24, 31, 42, 55][n]?).getD 0
theorem superadditive (a b : Fin 8) :
    (a : Nat) + b ≤ 7 → cap a + cap b ≤ cap ((a : Nat) + b) := by
  revert a b
  decide +kernel

def compositions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => ((List.range (n+1)).attach).flatMap fun ⟨i, hi⟩ =>
      (compositions (n-i)).map ((i+1) :: ·)
termination_by n => n
decreasing_by omega

def score (p : List Nat) : Nat := (p.map cap).sum
def split (n : Nat) := (compositions n).filter (fun p => 2 ≤ p.length)
theorem large_split_caps :
    (split 5).all (fun p => score p < 30 || p == [2,3] || p == [3,2]) = true ∧
    (split 6).all (fun p => score p < 40 || p == [3,3]) = true ∧
    (split 7).all (fun p => score p < 50) = true := by decide +kernel

theorem complete (p : List Nat) (hp : ∀ x ∈ p, 0 < x) :
    p ∈ compositions p.sum := by
  induction p with
  | nil => simp [compositions]
  | cons a p ih =>
    have hA := hp a (by simp)
    have hP : ∀ x ∈ p, 0 < x := by
      intro x hx
      exact hp x (by simp [hx])
    have hmem := ih hP
    let i := a-1
    have hS : (a::p).sum = (i+p.sum)+1 := by simp [i]; omega
    rw [hS, compositions, List.mem_flatMap]
    have hi : i ∈ List.range (i+p.sum+1) := List.mem_range.mpr (by omega)
    refine ⟨⟨i,hi⟩, by simp, ?_⟩
    rw [List.mem_map]
    refine ⟨p, ?_, ?_⟩
    · simpa using hmem
    · dsimp [i]
      congr 1
      omega
theorem split_bound (p : List Nat) (hp : ∀ x ∈ p, 0 < x) (hlen : 2 ≤ p.length) :
    (p.sum = 5 → score p < 30 ∨ p = [2,3] ∨ p = [3,2]) ∧
    (p.sum = 6 → score p < 40 ∨ p = [3,3]) ∧
    (p.sum = 7 → score p < 50) := by
  have hm : p ∈ split p.sum := by
    simp [split, complete p hp, hlen]
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    have t := (List.all_eq_true.mp large_split_caps.1) p (hs ▸ hm)
    simpa [or_assoc] using t
  · intro hs
    have t := (List.all_eq_true.mp large_split_caps.2.1) p (hs ▸ hm)
    simpa using t
  · intro hs
    have t := (List.all_eq_true.mp large_split_caps.2.2) p (hs ▸ hm)
    simpa using t
#print axioms split_bound
#print axioms superadditive
#print axioms large_split_caps
#print axioms complete
end C8Component
