module

public import K4D9F.F4
import K4D9W61.Cell

/-!
K4D9F.D7 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **3** open cells (3,4), (4,3), (5,2): restacked
on F4 (`le42_of_cells4_16`) with cell (6,1) (`K4D9W61.openCell9_61`) closed (best-so-far conditional theorem;
native, Neon review pending; NOT the final theorem). Private import of K4D9W61.Cell. (Former E7-based D7 in
w61d9/b3split/dbak.)
-/

@[expose] public section

namespace K4D9F

open SimpleGraph KGen K4D10F

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem le42_of_cells3_61 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c34 : OpenCell9 G C hC 3 4) (c43 : OpenCell9 G C hC 4 3) (c52 : OpenCell9 G C hC 5 2) : C.card ≤ 42 :=
  le42_of_cells4_16 G hC8 C hC hdeg c34 c43 c52 (K4D9W61.openCell9_61 G hC8 C hC hdeg)

end K4D9F

end
