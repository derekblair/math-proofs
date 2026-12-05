module

public import K4D9F.B8
import K4D9F.C34fin

/-!
K4D9F.B7 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **7** open cells left after the B5 cells, (3,3) and
(3,4) (`openCell9_34`: component shapes + min-degree classification + U-free QH cores + K4D9U3 survivor jobs)
(best-so-far conditional theorem; native, Neon review pending; NOT the final theorem). Private import of C34fin.
-/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem le42_of_cells7 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c07 : OpenCell9 G C hC 0 7) (c16 : OpenCell9 G C hC 1 6) (c25 : OpenCell9 G C hC 2 5)
    (c43 : OpenCell9 G C hC 4 3) (c52 : OpenCell9 G C hC 5 2) (c61 : OpenCell9 G C hC 6 1)
    (c70 : OpenCell9 G C hC 7 0) : C.card ≤ 42 :=
  le42_of_cells8 G hC8 C hC hdeg c07 c16 c25 (openCell9_34 G hC8 C hC hdeg) c43 c52 c61 c70

end K4D9F
end
