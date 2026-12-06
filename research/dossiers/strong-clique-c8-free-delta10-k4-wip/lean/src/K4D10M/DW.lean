module

public import K4D10M.D2C

/-!
K4D10M.DW — chM and d2c for an arbitrary finite vertex type `W` (native, Neon review pending).
Transport along `Fintype.equivFin` with `Iso.comap`.
-/

public section
namespace K4D10M
open SimpleGraph

theorem chW {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hn9 : 9 ≤ Fintype.card W) (hn : Fintype.card W ≤ 13)
    (hδ : ∀ v, 4 ≤ G.degree v) (hfree : ¬ cycleGraph 8 ⊑ G) (L : ℕ) (hL9 : 9 ≤ L)
    (hLn : L ≤ Fintype.card W) : ¬ cycleGraph L ⊑ G := by
  classical
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let I : G.comap e ≃g G := Iso.comap e G
  intro hc
  refine chM (Fintype.card W) hn9 hn (G.comap e) (fun v => ?_) (fun h => hfree (h.trans ⟨I.toCopy⟩))
    L hL9 hLn (hc.trans ⟨I.symm.toCopy⟩)
  have h1 := I.degree_eq v
  have h2 := hδ (I v)
  convert h2 using 1
  rw [← h1]

theorem d2cW {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hn8 : 8 ≤ Fintype.card W) (hn : Fintype.card W ≤ 13)
    (h2 : KGLow.IsTwoConnected G) (hδ : ∀ v, 4 ≤ G.degree v) : cycleGraph 8 ⊑ G := by
  by_contra hfree
  obtain ⟨u, p, hp, hlen⟩ := KGLow.dirac_two_connected_cycle G h2 (s := 4) (by norm_num) hδ
  have hle := cycle_length_le hp
  have hcont : cycleGraph p.length ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).2 ⟨u, p, hp, rfl⟩
  rcases Nat.lt_or_ge p.length 9 with h | h
  · exact hfree (by rw [show p.length = 8 by omega] at hcont; exact hcont)
  · exact chW G (by omega) hn hδ hfree p.length h hle hcont

end K4D10M
end
