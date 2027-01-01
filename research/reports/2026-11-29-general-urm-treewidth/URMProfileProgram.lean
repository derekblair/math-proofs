import URMProfileBranches

namespace URMForestLift.Reduction.Summary.Bits.Program.Bundle
open URMChoice URMSignedRank.Fiber
variable {b : ℕ} {R : Type} [CommRing R] (X : R)

/-- Reference expansion only. Carry the whole family at each list
position, including repeated masks. This never evaluates a polynomial,
uses a projection sign or takes a maximum. -/
def expand : Tree b → List (Bundle b)
  | .empty => [start b]
  | .add x t => (expand t).flatMap (add x)
  | .drop x t => (expand t).flatMap (drop x)
  | .edge x y req allow w t => (expand t).flatMap (insertEdge x y req allow w)
  | .join l r => (expand l).flatMap fun p => (expand r).flatMap (merge p)

theorem extend_bind (x : Value R) (ys : Rows (State b) R)
    (g : State b → Rows (State b) R) :
    URMChoice.extend x (bindRows ys g) =
      ys.flatMap (fun y => URMChoice.extend x (URMChoice.extend y.2 (g y.1))) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold URMChoice.extend bindRows at ih ⊢
    rw [List.flatMap_cons,List.map_append,ih,List.flatMap_cons]
    rfl

/-- The equality preserves order and multiplicities, prior to any
aggregation. The signed sum of a single family's free-level signs is
always a unit, even for a family with several positions. -/
theorem expansion (t : Tree b) :
    Tracks X (expand t) (histories (compile X t)) := by
  induction t with
  | empty => exact start_spec X b
  | add x t ih =>
    exact flatten X ih (add x) (fun p => URMChoice.extend p.2 (introduce x p.1)) (add_spec X x)
  | drop x t ih =>
    exact flatten X ih (drop x) (fun p => URMChoice.extend p.2 (forget x p.1)) (drop_spec X x)
  | edge x y req allow w t ih =>
    exact flatten X ih (insertEdge x y req allow w)
      (fun p => URMChoice.extend p.2 (edge X x y req allow w p.1))
      (insertEdge_spec X x y req allow w)
  | join l r hl hr =>
    refine flatten X hl (fun p => (expand r).flatMap (merge p))
      (fun p => URMChoice.extend p.2 (bindRows (histories (compile X r)) (join p.1))) ?_
    intro p hp
    rw [extend_bind]
    exact flatten X hr (merge p)
      (fun q => URMChoice.extend (read X p).2 (URMChoice.extend q.2 (join p.state q.1)))
      (fun q hq => merge_specification X p q hp hq)

theorem present {p : Bundle b} (h : p.Sound) : ∃ l, l ∈ p.levels := by
  obtain ⟨i,hi⟩ := h.2
  cases e : p.levels with
  | nil =>
    have ne : (-1 : ℤ)^i ≠ 0 := pow_ne_zero _ (by decide)
    exact (ne (by simpa [e,totalSign] using hi.symm)).elim
  | cons l ls => exact ⟨l,by simp⟩

end URMForestLift.Reduction.Summary.Bits.Program.Bundle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.extend_bind
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.expansion
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.present
