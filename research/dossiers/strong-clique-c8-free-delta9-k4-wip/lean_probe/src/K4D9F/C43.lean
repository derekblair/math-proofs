module

public import K4D9F.MainC
import K4D9P.Cell43.Main9

/-! K4D9F.C43 — the (4,3) open cell at Δ = 9 from `K4D9P.Cell43.cell43_d9` (phase B1 link; private import, so downstream
modules load only the statement; native, Neon review pending). -/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem openCell9_43 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 4 3 :=
  fun U hU hT _ _ => K4D9P.Cell43.cell43_d9 G hC8 C hC hdeg U hU hT

end K4D9F
end
