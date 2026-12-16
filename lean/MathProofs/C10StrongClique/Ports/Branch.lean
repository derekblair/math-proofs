import MathProofs.C10StrongClique.Ports.Bound

/-! Branch only on optional ambient edges. A leaf is checked with
the required edges and all edges still permitted along its branch. -/

namespace C10Profile.Ports

variable {n d : ℕ}

def setEdge (l : Rel n) (x y : P n) (b : Bool) : Rel n := fun i j =>
  if (i=x ∧ j=y) ∨ (i=y ∧ j=x) then b else l i j

inductive Cert (n : ℕ) where
  | leaf (s : Data n)
  | branch (x y : P n) (yes no : Cert n)

def check (d : ℕ) (l u : Rel n) : Cert n → Bool
  | .leaf s => decide (Valid d l u s)
  | .branch x y a b => check d (setEdge l x y true) u a && check d l (setEdge u x y false) b

theorem sound {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {c : P n ↪ V} {l u : Rel n}
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G) (cap : ∀ x, G.degree x ≤ d)
    (t : Cert n) (m : Model G H c l u) (ok : check d l u t = true) : H.edgeFinset.card ≤ target d := by
  induction t generalizing l u with
  | leaf s => exact bound m sub strong free cap (of_decide_eq_true ok)
  | branch x y a b ha hb =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true _ _ |>.mp ok
    by_cases xy : G.Adj (c x) (c y)
    · apply ha ⟨?_,m.high,m.pair,m.cover⟩ yes
      intro i j e
      unfold setEdge at e
      split at e
      · rcases ‹_ ∨ _› with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact xy
        · exact xy.symm
      exact m.low i j e
    · apply hb ⟨m.low,?_,m.pair,m.cover⟩ no
      intro i j e
      unfold setEdge
      split
      · rcases ‹_ ∨ _› with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (xy e).elim
        · exact (xy e.symm).elim
      exact m.high _ _ e

def Verified (d : ℕ) (g : C8Skeleton.Graph) (t : Cert n) := check d (graph g) (fun _ _ => true) t = true

instance (g) (t : Cert n) : Decidable (Verified d g t) := by unfold Verified; infer_instance

end C10Profile.Ports
