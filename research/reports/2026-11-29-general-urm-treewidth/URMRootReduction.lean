import URMScoreCells
import URMActivity

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth Finset URMChoice
open scoped Classical
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {G : SimpleGraph V} {td : NiceTD V} {a : Input V}

noncomputable def expanded (a : Input V) (t : ℕ) (td : NiceTD V) :=
  histories (compile (Polynomial.X : Poly) (instructions a t td))

/-- Open soundness obligation. The full run must be safe for the
same matching whose selection explains this position. -/
def Witnessed (a : Input V) (t : ℕ) (td : NiceTD V) (G : SimpleGraph V) :=
  ∀ p ∈ expanded a t td, ∃ M r, Selection G a Polynomial.X td (fun _ => 0) p M ∧
    Graph.Agrees M r ∧ Graph.Pass G M r

/-- Open signed pushforward obligation, before filtering for the
optimum. The right side ranges over full endpoint orders. -/
def Balanced (a : Input V) (t : ℕ) (td : NiceTD V) (G : SimpleGraph V) :=
  ∀ w, ((expanded a t td).map fun p => atWeight p.2 w).sum = polynomialAt td G a w

/-- Integer coefficients give completeness in score without assuming
a choice of preimage history for each endpoint order. -/
theorem score_reached (h : td.RootValid G t) (balance : Balanced a t td G)
    (w : ℤ) (present : (uniqueAt G a w).Nonempty) :
    ∃ p ∈ expanded a t td, p.2.1 = w := by
  by_contra absent
  apply polynomial_ne h a w present
  rw [← balance w]
  have zeros : ((expanded a t td).map fun p => atWeight p.2 w) =
      (expanded a t td).map (fun _ => (0 : Poly)) := by
    apply List.map_congr_left
    intro p hp
    exact if_neg (fun eq => absent ⟨p,hp,eq⟩)
  rw [zeros]
  simp

theorem score_sound (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (witness : Witnessed a t td G) {p} (hp : p ∈ expanded a t td) :
    (uniqueAt G a p.2.1).Nonempty := by
  obtain ⟨M,r,sel,eq,pass⟩ := witness p hp
  have hu := (Graph.unique_iff sel.matched).mpr ⟨r,eq,pass⟩
  refine ⟨M,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,sel.matched,sel.score.symm⟩,?_,sel.allowed⟩,hu⟩⟩
  intro e he
  apply sel.required e _ he
  change e ∈ (↑td.introEdges : Set (Sym2 V))
  rw [h.2.2]
  exact req he

/-- Conditional correctness of the actual numbered solver. Neither
a no-cancellation test inside a child nor an extra completeness hypothesis is used. -/
theorem solve_of_cells (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (witness : Witnessed a t td G) (balance : Balanced a t td G) :
    let ans := solve (Polynomial.X : Poly) (instructions a t td)
    (ans = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, ans = some v →
      (uniqueAt G a v.1).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ v.1) ∧
      ∀ i, v.2.coeff i = (((uniqueAt G a v.1).filter (fun M => M.card = i)).card : ℤ) := by
  intro ans
  obtain ⟨empty,present⟩ := solve_all a (Polynomial.X : Poly) h
  constructor
  · refine empty.trans ?_
    change expanded a t td = [] ↔ _
    constructor
    · intro nil w hw
      obtain ⟨p,hp,_⟩ := score_reached h balance w hw
      simp [nil] at hp
    · intro noneAt
      cases eq : expanded a t td with
      | nil => rfl
      | cons p ps =>
        have hp : p ∈ expanded a t td := by simp [eq]
        exact (noneAt _ (score_sound h req witness hp)).elim
  · intro v hv
    obtain ⟨⟨p,hp,score⟩,bound,mass⟩ := present v hv
    refine ⟨score ▸ score_sound h req witness hp,?_,?_⟩
    · intro w hw
      obtain ⟨q,hq,eq⟩ := score_reached h balance w hw
      exact eq ▸ bound q hq
    · intro i
      rw [mass.trans (balance v.1)]
      exact polynomial_coeff h a v.1 i

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.score_reached
#print axioms URMForestLift.Reduction.Summary.Bits.Program.score_sound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_of_cells
