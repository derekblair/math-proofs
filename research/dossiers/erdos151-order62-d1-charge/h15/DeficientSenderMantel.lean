import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

namespace DeficientSenderMantel
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a nine-neighbor link, if the positively scored sender's
    X part is triangle-free, its old--X incidences must supply
    the difference after root--old edges and the Mantel cap. -/
theorem incidence_lower {old mid total : ℕ}
    (triangleFree : G.CliqueFree 3)
    (size : Fintype.card V = 8 - old)
    (decompose : total ≤ old + mid + G.edgeFinset.card)
    (positive : 27 < 2 * total) :
    14 - old - ((8 - old)^2 / 4) ≤ mid := by
  have cap := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) triangleFree
  rw [SimpleGraph.turanNumber_two, size] at cap
  omega

end DeficientSenderMantel

#print axioms DeficientSenderMantel.incidence_lower
