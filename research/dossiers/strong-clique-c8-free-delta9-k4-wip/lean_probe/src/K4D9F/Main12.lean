module

public import K4D9F.C43

/-!
K4D9F.Main12 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **12** open cells other than (4,3) (best-so-far
conditional theorem; (4,3) is discharged by `K4D9F.openCell9_43`; native, Neon review pending; NOT the final theorem).
-/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem le42_of_cells12 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c07 : OpenCell9 G C hC 0 7) (c16 : OpenCell9 G C hC 1 6) (c25 : OpenCell9 G C hC 2 5) (c33 : OpenCell9 G C hC 3 3)
    (c34 : OpenCell9 G C hC 3 4) (c42 : OpenCell9 G C hC 4 2) (c50 : OpenCell9 G C hC 5 0) (c51 : OpenCell9 G C hC 5 1)
    (c52 : OpenCell9 G C hC 5 2) (c60 : OpenCell9 G C hC 6 0) (c61 : OpenCell9 G C hC 6 1) (c70 : OpenCell9 G C hC 7 0) :
    C.card ≤ 42 :=
  le42_of_cells G hC8 C hC hdeg
    ⟨c07, c16, c25, c33, c34, c42, openCell9_43 G hC8 C hC hdeg, c50, c51, c52, c60, c61, c70⟩

end K4D9F
end
