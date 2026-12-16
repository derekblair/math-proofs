import MathProofs.TomarPencil.GridCoverage
import MathProofs.TomarPencil.PencilLines
import MathProofs.TomarPencil.ProjectiveArc

/-! The pencil exclusion with the six intersections stated explicitly,
first for the secant data and then for a finite projective plane. -/
namespace TomarPencil
open Configuration Finset Ambient

theorem no_six_lines {P L : Type*} [DecidableEq P] [DecidableEq L]
    {A : Arc P L} (o : P) (X : Fin 4 → Finset P) (plane : ∀ i, A.Closed (X i))
    (shared : ∀ i j, i ≠ j → ∃ l ∈ A.pencil o, X i ∩ X j = A.block l)
    (six : SixDistinct X) : False :=
  no_pencil.false (Pencil.ofLines o X plane shared six)

open scoped Classical in
/-- Page 1. The ambient plane has order twelve. Each of its lines meets
the arc in zero or four points. The point sets of the four subplanes
have the traces proved in `Ambient.traces_of_embedding`. -/
theorem no_projective_pencil {P L : Type*} [Membership P L] [ProjectivePlane P L]
    [Fintype P] [Fintype L] (ord : ProjectivePlane.order P L = 12)
    (K : Finset P) (arc : ZeroOrFour L K) (o : P) (X : Fin 4 → Finset P)
    (sub : ∀ i, X i ⊆ K) (plane : ∀ i, OrderThreeTraces L (X i))
    (shared : ∀ i j, i ≠ j → ∃ l : L, o ∈ l ∧ (traceOn K l).Nonempty ∧
      X i ∩ X j = traceOn K l)
    (six : SixDistinct X) : False := by
  have hne : K.Nonempty := (card_pos.mp (show 0 < (X 0).card by
    rw [(plane 0).1]; decide)).mono (sub 0)
  refine no_six_lines (A := secants ord hne arc) o X
    (fun i => closed ord hne arc (sub i) (plane i)) ?_ six
  intro i j ne
  obtain ⟨l,ho,hl,e⟩ := shared i j ne
  refine ⟨l,Arc.mem_pencil _ |>.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,
    mem_traceOn.mpr ⟨mem_univ _,ho⟩⟩,?_⟩
  exact e.trans (trace_eq K l).symm

end TomarPencil
