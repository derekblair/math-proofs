module

public import K4D9B.QHN

/-!
K4D9B.QH25 — the (2,5)-QH leaf test on `N` vertices and its soundness (core Lean; native, Neon review pending).
`qhOK N A R7 R6 w7 w6 a`: the witness paths `w7`, `w6` are paths on 7 resp. 6 vertices of `A` whose end masks are `R7`, `R6`,
every 7-path-free set has ≤ a vertices (`abound`), and the 4-class DFS finds no admissible pair (`nd`, fin := false).
`qhOK_sound`: for any `g` with `Inv g A 0`, a passing test gives both QH conclusions.
-/

@[expose] public section
namespace K4D9B
open K4D10S.CS

def qhOK (N A : Nat) (R7 R6 : List Nat) (w7 w6 : List (List Nat)) (a : Nat) : Bool :=
  R7 == masks N w7 && R6 == masks N w6 && w7.all (pathOK N A 7) && w6.all (pathOK N A 6) && noself N R7 &&
    noself N R6 && abound N R7 a && nd N A R7 R6 (fun _ _ => false) N 0 0 0 0

theorem qhOK_sound {N : Nat} (hN : N ≤ 16) {g : Nat → Nat → Bool} {A : Nat} (hI : Inv g A 0) {R7 R6 : List Nat}
    {w7 w6 : List (List Nat)} {a : Nat} (h : qhOK N A R7 R6 w7 w6 a = true) :
    (∀ S, S < 2 ^ N → FreeS N g S → popc N S ≤ a) ∧ (∀ S T, AdmS N g S T → False) := by
  simp only [qhOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨e7, e6⟩, p7⟩, p6⟩, n7⟩, n6⟩, hb⟩, hnd⟩ := h
  have h7 : Rsound N R7 g 7 := e7 ▸ masks_sound hN w7 hI p7
  have h6 : Rsound N R6 g 6 := e6 ▸ masks_sound hN w6 hI p6
  exact ⟨fun S hS hf => abound_sound h7 n7 hb S hS hf,
    fun S T hadm => by have := adm_fin hN hI h7 h6 n7 n6 hnd S T hadm; exact absurd this (by decide)⟩

end K4D9B
end
