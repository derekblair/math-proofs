module

public import K4D9F.MainC
import K4D9F.C34
import K4D9R.Fam.F7s
import K4D9R.Fam.F8s
import K4D9R.Fam.F9a
import K4D9R.Fam.F73
import K4D9R.Fam.F55

/-! K4D9F.C34fin — the (3,4) open cell at Δ = 9, with the survivor families F7s/F8s/F9a/F73/F55 (native, Neon review
pending). -/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem openCell9_34 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 3 4 :=
  openCell9_34_of K4D9R.Fam.F7s.fam K4D9R.Fam.F8s.fam K4D9R.Fam.F9a.fam K4D9R.Fam.F73.fam K4D9R.Fam.F55.fam
    G hC8 C hC hdeg

end K4D9F
end
