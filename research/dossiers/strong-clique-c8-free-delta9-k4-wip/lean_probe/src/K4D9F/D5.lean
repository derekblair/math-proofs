module

public import K4D9F.D6
import K4D9F.C34fin

/-!
K4D9F.D5 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **1** open cell (4,3): D6 (`le42_of_cells2_61_52`)
with cell (3,4) (`K4D9F.openCell9_34`, C34fin) closed (best-so-far conditional theorem; native, Neon review pending;
NOT the final theorem). Private import of K4D9F.C34fin.
-/

@[expose] public section

namespace K4D9F

open SimpleGraph KGen K4D10F

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem le42_of_cells1_43 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c43 : OpenCell9 G C hC 4 3) : C.card ≤ 42 :=
  le42_of_cells2_61_52 G hC8 C hC hdeg (openCell9_34 G hC8 C hC hdeg) c43

end K4D9F

end
