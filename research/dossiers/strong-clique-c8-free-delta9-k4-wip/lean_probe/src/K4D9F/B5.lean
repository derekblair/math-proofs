module

public import K4D9F.MainC
import K4D9F.Cell50
import K4D9F.C42
import K4D9V.Graph
import K4D9X.Graph

/-!
K4D9F.B5 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **9** open cells other than the B5 cells closed so far,
(4,2) (`openCell9_42`), (5,0) (`cell50_9`), (5,1) (`K4D9V.cell51_9'`) and (6,0) (`K4D9X.cell60_9'`) (best-so-far conditional
theorem, independent of the (4,3) link build; native, Neon review pending; NOT the final theorem). Private imports.
-/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem openCell9_50 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 5 0 :=
  cell50_9 G hC8 C hC hdeg

theorem openCell9_51 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 5 1 :=
  K4D9V.cell51_9' G hC8 C hC hdeg

theorem openCell9_60 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 6 0 :=
  K4D9X.cell60_9' G hC8 C hC hdeg

theorem le42_of_cells9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c07 : OpenCell9 G C hC 0 7) (c16 : OpenCell9 G C hC 1 6) (c25 : OpenCell9 G C hC 2 5) (c33 : OpenCell9 G C hC 3 3)
    (c34 : OpenCell9 G C hC 3 4) (c43 : OpenCell9 G C hC 4 3) (c52 : OpenCell9 G C hC 5 2) (c61 : OpenCell9 G C hC 6 1)
    (c70 : OpenCell9 G C hC 7 0) : C.card ≤ 42 :=
  le42_of_cells G hC8 C hC hdeg
    ⟨c07, c16, c25, c33, c34, openCell9_42 G hC8 C hC hdeg, c43, openCell9_50 G hC8 C hC hdeg,
      openCell9_51 G hC8 C hC hdeg, c52, openCell9_60 G hC8 C hC hdeg, c61, c70⟩

end K4D9F
end
