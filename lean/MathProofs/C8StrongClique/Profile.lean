import MathProofs.C8StrongClique.C8MatchingBound

/-! A strong clique is the edge set of a spanning subgraph H. Only the
ambient graph G has to supply the connecting edges. -/
namespace C8Profile
open C8Skeleton

def target (d : ℕ) : ℕ :=
  match d with
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 10
  | 4 => 14
  | 5 => 19
  | 6 => 23
  | n+7 => 7 * (n+7) - 21

theorem tail_eq {d : ℕ} (h : 7 ≤ d) : target d = 7*d-21 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 7 n]
  rfl

def Free {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8

def sizes (d : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
    H ≤ G ∧ StrongEdges G H ∧ Free G ∧ (∀ v, G.degree v ≤ d) ∧ H.edgeFinset.card = n}

end C8Profile
