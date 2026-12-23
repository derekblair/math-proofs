import URMPieceWitness

namespace URMForestLift.Reduction.Piece

variable {I V W R : Type} [LinearOrder W]
variable (d : Data I V W R) {a c : Set I} {s t : I → Prop}

/-- A run restricted to a spanning subgraph is already a run on the whole input. -/
theorem extendRun (sub : a ⊆ c) (run : On d.ends d.weight a s)
    (span : ∀ i ∈ c, Path d.ends (fun e => e ∈ a ∧ d.weight i ≤ d.weight e)
      (d.ends i).1 (d.ends i).2) : On d.ends d.weight c s := by
  refine ⟨fun i hi => sub (run.sub i hi),run.forest,?_⟩
  intro i hi
  apply transport id _ (span i hi)
  intro j hj
  exact transport id (fun e he => direct e ⟨he.1,hj.2.trans he.2⟩) (run.span j hj.1)

/-- The selected edges must already survive the child substitution. -/
theorem safeSubstitution (sub : a ⊆ c) (kept : Safe d c a)
    (run : On d.ends d.weight a s) (full : On d.ends d.weight c t)
    (span : ∀ i ∈ c, Path d.ends (fun e => e ∈ a ∧ d.weight i ≤ d.weight e)
      (d.ends i).1 (d.ends i).2) : Safe d c t ↔ Safe d a s := by
  refine ⟨childSafe d sub run full, fun h => ?_⟩
  exact childSafe d (Set.Subset.refl c) full (extendRun d sub run span)
    (fun i hi sel => h i (kept i hi sel) sel)

variable {E F : Type} [LinearOrder E] [LinearOrder V]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}
    {q : F → V × V} {v : F → W} {k u : E ⊕ F → Prop}

def glued (g : Tree E V) (q : F → V × V) (w : E → W) (v : F → W)
    (sel : W → Prop) (rank : V → R) : Data (E ⊕ F) V W R :=
  ⟨Sum.elim g.ends q, Sum.elim w v, sel, rank⟩

def inputs (a : Set E) : Set (E ⊕ F) := Sum.elim a (fun _ => True)

/-- First substitute the retained child forest, then contract it. The
exterior can include parallel occurrences or a single newly introduced edge. -/
theorem compressedSafe (tr : Trace w b g l r) (out : Exterior g b q)
    {a : Set E} (child : On g.ends w a (fun e => e ∈ g.edges))
    (sel : W → Prop) (rank : V → R)
    (ok : ∀ i ∈ a, sel (w i) → i ∈ g.edges)
    (full : On (Sum.elim g.ends q) (Sum.elim w v) (inputs a) u)
    (small : On (Sum.elim r.ends q) (Sum.elim w v) (active r) k) :
    Safe (glued g q w v sel rank) (inputs a) u ↔
      Safe (glued r q w v sel rank) (active r) k := by
  let D := glued g q w v sel rank
  have sub : ∀ ⦃j : E ⊕ F⦄, active g j → inputs a j := by
    rintro (i|j) hi
    · exact child.sub i hi
    · trivial
  have kept : Safe D (inputs a) (active g) := by
    rintro (i|j) hi h
    · exact ok i hi h
    · trivial
  have span : ∀ i ∈ (inputs a : Set (E ⊕ F)),
      Path D.ends (fun e => active g e ∧ D.weight i ≤ D.weight e)
        (D.ends i).1 (D.ends i).2 := by
    rintro (i|j) hi
    · exact transport id (fun e he => direct (p := D.ends) (Sum.inl e) he) (child.span i hi)
    · exact direct (p := D.ends) (Sum.inr j) ⟨trivial,le_rfl⟩
  rw [safeSubstitution D (a := active g) (c := inputs a) sub kept (tr.liftOn out small) full span]
  constructor
  · intro h i hi si
    have z := h i (tr.activeSub i hi) si
    exact z.resolve_right (fun y => y.2 hi)
  · intro h i hi si
    by_cases live : active r i
    · exact .inl (h i live si)
    · exact .inr ⟨hi,live⟩

end URMForestLift.Reduction.Piece
#print axioms URMForestLift.Reduction.Piece.extendRun
#print axioms URMForestLift.Reduction.Piece.safeSubstitution
#print axioms URMForestLift.Reduction.Piece.compressedSafe
