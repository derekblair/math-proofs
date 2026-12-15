import MathProofs.C8StrongClique.Imports

namespace C8Skeleton

def StrongEdges {V : Type*} (G H : SimpleGraph V) : Prop :=
  ∀ ⦃x y u v : V⦄, H.Adj x y → H.Adj u v →
    x = u ∨ x = v ∨ y = u ∨ y = v ∨ G.Adj x u ∨ G.Adj x v ∨ G.Adj y u ∨ G.Adj y v

end C8Skeleton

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

namespace C8Skeleton.ContactMask

/-- A convenient form of the target when the cap is at least six. -/
def capTarget (d : ℕ) : ℕ := if d = 6 then 23 else 7*d-21

end C8Skeleton.ContactMask
