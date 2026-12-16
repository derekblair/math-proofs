import MathProofs.C8StrongClique.Profile

/-! An ordinary cycle may have chords. The selected spanning subgraph H
can use arbitrary edges of the ambient graph G to witness strength. -/

namespace C10Profile

def target (d : ℕ) : ℕ :=
  match d with
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 10
  | 4 => 18
  | 5 => 22
  | 6 => 28
  | 7 => 34
  | 8 => 39
  | n+9 => 9 * (n+9) - 36

theorem tail_eq {d : ℕ} (h : 9 ≤ d) : target d = 9*d-36 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 9 n]
  rfl

def Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 10

abbrev StrongEdges {V : Type*} (G H : SimpleGraph V) := C8Skeleton.StrongEdges G H

def sizes (d : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
    H ≤ G ∧ StrongEdges G H ∧ Free G ∧
      (∀ v, G.degree v ≤ d) ∧ H.edgeFinset.card = n}

end C10Profile
