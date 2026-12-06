module

public import K4D9F.C16
public import K4D9B.Usc13

/-! K4D9F.C16fin — cell (1,6) at Δ = 9, discharging `U_sc(12) ≤ 30` / `U_sc(13) ≤ 33` with K4D9B.Usc13
(native, Neon review pending). -/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **cell (1,6) at Δ = 9** -/
theorem openCell9_16 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 1 6 :=
  openCell9_16_of G hC8 C hC hdeg (fun hsp Q hQ => K4D9B.St.usc12 G hdeg hC8 C hC hsp Q hQ)
    (fun hsp Q hQ => K4D9B.St.usc13 G hdeg hC8 C hC hsp Q hQ)

end K4D9F
end
