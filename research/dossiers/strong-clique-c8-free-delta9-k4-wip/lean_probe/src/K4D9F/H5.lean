module

public import K4D9F.B6
import K4D9W52.Cell

/-!
K4D9F.H5 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **5** open cells left after (6,1) and (5,2)
(`K4D9W52.openCell9_52`: E ≤ 3 `cell52_le3`, E = 4 `K4D9Y.cell52_le4`, E = 5..10 trees with K4D9U5 genU(5) certificates
over the T = 2 exterior: induced P3/K3 for E = 5, 6, induced K4−e / K4 / K5 for E ≥ 7) (best-so-far conditional theorem;
native, Neon review pending; NOT the final theorem). Private import of K4D9W52.Cell.
-/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem le42_of_cells5 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c07 : OpenCell9 G C hC 0 7) (c16 : OpenCell9 G C hC 1 6) (c25 : OpenCell9 G C hC 2 5)
    (c43 : OpenCell9 G C hC 4 3) (c70 : OpenCell9 G C hC 7 0) : C.card ≤ 42 :=
  le42_of_cells6 G hC8 C hC hdeg c07 c16 c25 c43 (K4D9W52.openCell9_52 G hC8 C hC hdeg) c70

end K4D9F
end
