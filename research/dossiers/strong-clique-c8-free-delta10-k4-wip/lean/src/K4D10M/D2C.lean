module

public import K4D10M.CHM
public import KGLow.Woodall_Dirac

/-!
K4D10M.D2C — (native, Neon review pending). A 2-connected graph on `Fin n`, 8 ≤ n ≤ 13, with minimum degree ≥ 4
contains `cycleGraph 8`. Dirac (KGLow.dirac_two_connected_cycle, s = 4) gives a cycle of length ≥ 8; length 8 is the
claim, lengths 9..n contradict CH (K4D10M.chM).
-/

public section
namespace K4D10M
open SimpleGraph

theorem cycle_length_le {W : Type*} [Fintype W] {G : SimpleGraph W} {u : W} {p : G.Walk u u}
    (hp : p.IsCycle) : p.length ≤ Fintype.card W := by
  have h1 := hp.support_nodup.length_le_card
  have h2 : p.support.tail.length = p.length := by
    rw [List.length_tail, Walk.length_support]; omega
  omega

theorem d2c (n : ℕ) (hn8 : 8 ≤ n) (hn : n ≤ 13) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : KGLow.IsTwoConnected G) (hδ : ∀ v, 4 ≤ G.degree v) : cycleGraph 8 ⊑ G := by
  by_contra hfree
  obtain ⟨u, p, hp, hlen⟩ := KGLow.dirac_two_connected_cycle G h2 (s := 4) (by norm_num) hδ
  have hle := cycle_length_le hp
  rw [Fintype.card_fin] at hle hlen
  have hcont : cycleGraph p.length ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).2 ⟨u, p, hp, rfl⟩
  rcases Nat.lt_or_ge p.length 9 with h | h
  · exact hfree (by rw [show p.length = 8 by omega] at hcont; exact hcont)
  · exact chM n (by omega) hn G hδ hfree p.length h hle hcont

end K4D10M
end
