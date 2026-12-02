module

public import K4D10F.Ext
public import K4D10G.Cell43.Main

/-!
K4D10F.MainC — Theorem 1 at Δ = 10 **conditional on the open cells** (native, Neon review pending; NOT the final theorem).
`OpenCell G C hC u t` is the statement still to be proved for the cell (u, t): a Tutte–Berge set U with |U| = u, T = t,
C 7-sparse and |C| + e(G[U]) ≤ 10u + hD t gives |C| ≤ 49. The frame closes every cell with 10u + hD t ≤ 49
((0,·), (1,·), (2,≤4), (3,≤3), (4,≤1)); (4,3) is `K4D10G.Cell43.cell43_d10`. Open: (2,5), (3,4), (4,2), (5,0), (5,1),
(5,2), (6,0), (6,1), (7,0).
-/

@[expose] public section
namespace K4D10F
open SimpleGraph KGen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the statement still owed for cell (u, t) -/
def OpenCell (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (u t : ℕ) : Prop :=
  ∀ U : Finset V, U.card = u → compHalfSum (edgeInducedGraph G C hC.1) U = t →
    (∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) →
    C.card + (inducedEdges G U).card ≤ u * 10 + hD t → C.card ≤ 49

/-- all open cells -/
def OpenCells (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) :
    Prop :=
  OpenCell G C hC 2 5 ∧ OpenCell G C hC 3 4 ∧ OpenCell G C hC 4 2 ∧ OpenCell G C hC 5 0 ∧ OpenCell G C hC 5 1 ∧
    OpenCell G C hC 5 2 ∧ OpenCell G C hC 6 0 ∧ OpenCell G C hC 6 1 ∧ OpenCell G C hC 7 0

theorem le49_of_cells (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (hcells : OpenCells G C hC) :
    C.card ≤ 49 := by
  obtain ⟨U, hUT⟩ := tutte_berge_exists_strongClique G (by decide : 3 ≤ 4) hC8 C hC
  rcases frame G hC8 C hC hdeg U hUT with h | ⟨hsp, hb⟩
  · exact h
  obtain ⟨c25, c34, c42, c50, c51, c52, c60, c61, c70⟩ := hcells
  set T := compHalfSum (edgeInducedGraph G C hC.1) U with hT
  by_contra hgt
  push Not at hgt
  have hv : hD 0 = 0 ∧ hD 1 = 3 ∧ hD 2 = 10 ∧ hD 3 = 17 ∧ hD 4 = 23 ∧ hD 5 = 30 ∧ hD 6 = 36 ∧ hD 7 = 49 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu : U.card ≤ 7 := by omega
  have ht : T ≤ 7 := by omega
  rcases (by omega : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 5 ∨ U.card = 6 ∨
      U.card = 7) with hu | hu | hu | hu | hu | hu | hu | hu <;>
    rcases (by omega : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 ∨ T = 5 ∨ T = 6 ∨ T = 7) with ht | ht | ht | ht | ht | ht |
      ht | ht <;>
    rw [hu, ht] at hb <;> (try omega)
  · exact absurd (c25 U hu (hT.symm.trans ht) hsp hb) (by omega)
  · exact absurd (c34 U hu (hT.symm.trans ht) hsp hb) (by omega)
  · exact absurd (c42 U hu (hT.symm.trans ht) hsp hb) (by omega)
  · exact absurd (K4D10G.Cell43.cell43_d10 G hC8 C hC hdeg U hu (hT.symm.trans ht)) (by omega)
  · exact absurd (c50 U hu (hT.symm.trans ht) hsp hb) (by omega)
  · exact absurd (c51 U hu (hT.symm.trans ht) hsp hb) (by omega)
  · exact absurd (c52 U hu (hT.symm.trans ht) hsp hb) (by omega)
  · exact absurd (c60 U hu (hT.symm.trans ht) hsp hb) (by omega)
  · exact absurd (c61 U hu (hT.symm.trans ht) hsp hb) (by omega)
  · exact absurd (c70 U hu (hT.symm.trans ht) hsp hb) (by omega)

end K4D10F
end
