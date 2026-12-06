module

public import K4D9W61.B2
public import K4D9W61.B3

/-!
  `K4D9W61.Cell`: **the open cell (6,1) at Δ = 9** (native, Neon review pending). E ≤ hD 1 = 3 exterior C-edges
  (`avoid_hD`); E ≤ 1: `K4D9S.cell61_le1`; E = 2, 3: `K4D9W61.cell61_e2/e3`.
-/

@[expose] public section
namespace K4D9W61
open SimpleGraph KGen K4D10F

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem openCell9_61 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : K4D9F.OpenCell9 G C hC 6 1 := by
  intro U hU ht hsp _
  have h3 := avoid_hD G hC8 C hC U 1 ht (by norm_num) hsp
  have hD3 : hD 1 ≤ 3 := by decide
  rcases (by omega : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 1 ∨ (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 2 ∨
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 3) with h | h | h
  · exact K4D9S.cell61_le1 G hC8 C hC hdeg U hU h
  · exact cell61_e2 G hC8 C hC hdeg U hU ht h
  · exact cell61_e3 G hC8 C hC hdeg U hU ht h

end K4D9W61
end
