import URMTagRun

namespace URMForestLift.Reduction
open Piece
variable {E V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}
    {a c : Set E} {p q : E → V × V} {s : E → Prop}

/-- The greedy decisions in the substituted forest extend to all child
inputs by rejecting the old nonforest edges. The exterior is unchanged. -/
theorem Trace.extend_inputs (tr : Trace w b g l r)
    (out : Exterior g b (fun j : ↥c => q j.val))
    (child : On g.ends w a (fun e => e ∈ g.edges))
    {k : E ⊕ ↥c → Prop}
    (small : On (unionData r.ends q c) (unionData w w c) (active r) k) :
    On (unionData g.ends q c) (unionData w w c) (inputs a) (reopen g r k) := by
  let D := glued g (fun j : ↥c => q j.val) w (fun j => w j.val) (fun _ => True) id
  have sub : ∀ ⦃j : E ⊕ ↥c⦄, active g j → inputs a j := by
    rintro (i|j) hi
    · exact child.sub i hi
    · trivial
  have lifted := tr.liftOn (v := fun j : ↥c => w j.val) out small
  refine extendRun D (a := active g) (c := inputs a) sub lifted ?_
  rintro (i|j) hi
  · exact transport id (fun e he => direct (p := D.ends) (Sum.inl e) he) (child.span i hi)
  · exact direct (p := D.ends) (Sum.inr j) ⟨trivial,le_rfl⟩

/-- Restore one compressed piece, keeping the original occurrence type.
The decisions on the exposed occurrences and the exterior are copied.
Every contracted edge is restored and every old reject stays rejected. -/
theorem Trace.inflate (tr : Trace w b g l r)
    (child : On g.ends w a (fun e => e ∈ g.edges))
    (dis : Disjoint a c) (out : Exterior g b (fun j : ↥c => q j.val))
    (initialPairs : ∀ i ∈ r.edges, p i = r.ends i) (finalPairs : ∀ i ∈ a, q i = g.ends i)
    (outside : ∀ i ∈ c, p i = q i)
    (small : On p w (↑r.edges ∪ c : Set E) s) :
    ∃ t, On q w (a ∪ c : Set E) t ∧
      (∀ i ∈ a, t i ↔ i ∈ g.edges ∧ (i ∈ r.edges → s i)) ∧
      (∀ i ∈ c, t i ↔ s i) := by
  have inside : (↑r.edges : Set E) ⊆ a :=
    fun i hi => child.sub i ((Trace.paths g w b tr).1 hi)
  have apart : Disjoint (↑r.edges : Set E) c := dis.mono_left inside
  obtain ⟨k,krun,old,other⟩ := tag_run apart small initialPairs outside
  have active_eq : (inputs (↑r.edges : Set E) : E ⊕ ↥c → Prop) = active r := by
    funext j
    cases j <;> rfl
  rw [active_eq] at krun
  have full := tr.extend_inputs out child krun
  obtain ⟨t,good,main,ext⟩ := untag_run dis full finalPairs
  -- An exterior occurrence is active on both sides of the trace, so
  -- reopening cannot add it to the decisions made by the smaller run.
  have exterior_copy (j : ↥c) : t j.val ↔ k (.inr j) := by
    simpa [reopen, active] using ext j
  refine ⟨t,good,?_,fun i hi => (exterior_copy ⟨i,hi⟩).trans (other ⟨i,hi⟩)⟩
  intro i hi
  rw [main i hi]
  by_cases mem : i ∈ r.edges
  · have kept := (Trace.paths g w b tr).1 mem
    change (k (.inl i) ∨ i ∈ g.edges ∧ i ∉ r.edges) ↔ _
    simp [old i mem,kept,mem]
  · have lost : ¬ k (.inl i) := fun hk => mem (krun.sub _ hk)
    change (k (.inl i) ∨ i ∈ g.edges ∧ i ∉ r.edges) ↔ _
    simp [lost,mem]

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Trace.extend_inputs
#print axioms URMForestLift.Reduction.Trace.inflate
