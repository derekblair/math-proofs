module

public import K4D9F.F5
import K4D9F.C16fin

/-!
K4D9F.F4 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **4** open cells left after (1,6)
(`K4D9F.openCell9_16`, K4D9F.C16fin; Neon B3 review SOUND; usc12'/usc13 via route (a'), K4D9B.U12, Neon REVIEW_U12L SOUND) and (2,5), stacked on F5
(best-so-far conditional theorem; native; NOT the final theorem). Private import of K4D9F.C16fin.
-/

@[expose] public section

namespace K4D9F

open SimpleGraph KGen K4D10F

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem le42_of_cells4_16 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c34 : OpenCell9 G C hC 3 4) (c43 : OpenCell9 G C hC 4 3) (c52 : OpenCell9 G C hC 5 2)
    (c61 : OpenCell9 G C hC 6 1) : C.card ≤ 42 :=
  le42_of_cells5_25 G hC8 C hC hdeg (openCell9_16 G hC8 C hC hdeg) c34 c43 c52 c61

end K4D9F

end
