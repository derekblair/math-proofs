module

public import K4D9W52.Le3
public import K4D9Y.Graph
public import K4D9W52.B5
public import K4D9W52.B6
public import K4D9W52.B7
public import K4D9W52.B8
public import K4D9W52.B9
public import K4D9W52.B10

/-!
  `K4D9W52.Cell`: **the open cell (5,2) at Δ = 9** (native, Neon review pending). E ≤ hD 2 = 10 exterior C-edges
  (`avoid_hD`); E ≤ 3: `cell52_le3`; E = 4: `K4D9Y.cell52_le4`; E = 5..10: `K4D9W52.cell52_e5..e10`.
-/

@[expose] public section
namespace K4D9W52
open SimpleGraph KGen K4D10F

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem openCell9_52 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : K4D9F.OpenCell9 G C hC 5 2 := by
  intro U hU ht hsp _
  have h10 := avoid_hD G hC8 C hC U 2 ht (by norm_num) hsp
  have hD10 : hD 2 ≤ 10 := by decide
  rcases (by omega : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 3 ∨ (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 4 ∨
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 5 ∨ (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 6 ∨
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 7 ∨ (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 8 ∨
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 9 ∨ (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 10) with
    h | h | h | h | h | h | h | h
  · exact cell52_le3 G hC8 C hC hdeg U hU h
  · exact K4D9Y.cell52_le4 G hC8 C hC hdeg U hU h.le
  · exact cell52_e5 G hC8 C hC hdeg U hU ht h
  · exact cell52_e6 G hC8 C hC hdeg U hU ht h
  · exact cell52_e7 G hC8 C hC hdeg U hU ht h
  · exact cell52_e8 G hC8 C hC hdeg U hU ht h
  · exact cell52_e9 G hC8 C hC hdeg U hU ht h
  · exact cell52_e10 G hC8 C hC hdeg U hU ht h

end K4D9W52
end
