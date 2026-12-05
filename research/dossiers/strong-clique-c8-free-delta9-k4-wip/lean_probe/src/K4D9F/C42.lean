module

public import K4D9F.MainC
import K4D9P.Cell42.Main

/-! K4D9F.C42 — the (4,2) open cell at Δ = 9 from `K4D9P.Cell43.cell42_d9` (phase B5; private import; native, Neon review
pending). -/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem openCell9_42 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 4 2 :=
  fun U hU hT _ _ => K4D9P.Cell43.cell42_d9 G hC8 C hC hdeg U hU hT

end K4D9F
end
