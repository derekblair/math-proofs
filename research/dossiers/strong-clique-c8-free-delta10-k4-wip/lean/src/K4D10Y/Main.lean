module

public import K4D10Y.Q8
public import K4D10F.MainC
public import K4D10F.Small
public import K4D10F.Cell51
public import K4D10V.Graph
public import K4D10X.Graph
public import K4D10W.Graph

/-!
K4D10Y.Main — Theorem 1 at Δ = 10 (k = 4, bound 7(Δ − 3) = 49) assembled from the cells, **conditional on `Big34_9`**
(the (3,4) sub-case with one 9-vertex exterior component; the 8-vertex one is K4D10Y.Q8; native, Neon review pending). Every other cell is closed:
(2,5) Cell25, (3,4) except Big34 Cell34, (4,2)/(5,0) Small, (4,3) Cell43, (5,1) Cell51, (5,2) V.Graph,
(6,0)/(6,1) X.Graph, (7,0) W.Graph; the rest by the frame (K4D10F.MainC.le49_of_cells).
-/

@[expose] public section
namespace K4D10Y
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem openCells_of_big (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (hbig : Big34 G C hC) : OpenCells G C hC :=
  ⟨fun U hu ht hsp hb => cell25 G hC8 C hC hdeg U hu ht hsp hb,
   fun U hu ht hsp _ => cell34_of_big G hC8 C hC hdeg hbig U hu ht hsp,
   cell42 G hC8 C hC hdeg, cell50 G hC8 C hC hdeg,
   fun U hu ht hsp hb => cell51 G hC8 C hC hdeg U hu ht hsp hb,
   fun U hu ht hsp _ => K4D10V.cell52 G hC8 C hC hdeg U hu ht hsp,
   fun U hu ht hsp _ => K4D10X.cell6 G hC8 C hC hdeg U hu 0 (by decide) ht hsp,
   fun U hu ht hsp _ => K4D10X.cell6 G hC8 C hC hdeg U hu 1 le_rfl ht hsp,
   fun U hu ht hsp hb => K4D10W.cell70 G hC8 C hC hdeg U hu ht hsp hb⟩

/-- **Theorem 1 at Δ = 10, conditional on `Big34_9`.** -/
theorem le49_of_big9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (h9 : Big34_9 G C hC) : C.card ≤ 49 :=
  le49_of_cells G hC8 C hC hdeg (openCells_of_big G hC8 C hC hdeg (big34_of_9 G hC8 C hC h9))

end K4D10Y
end
