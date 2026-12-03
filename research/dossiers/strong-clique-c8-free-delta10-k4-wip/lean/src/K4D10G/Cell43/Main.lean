module

public import K4D10G.Cell43.MainCore
public import K4D10G.Cell43.Close7
public import K4D10G.Cell43.Close6
public import K4D10G.Cell43.Close8

/-!
K4D10G.Cell43.Main — **the (4,3) cell at Δ = 10** (bridge B1–B5; native, Neon review pending; independently
checked: indep_rest/VERDICT5.md, PASS 2026-12-02). For a C₈-free graph G with Δ(G) ≤ 10, a strong clique C ⊆ E(G) and a 4-set U with
compHalfSum(H, U) = 3 (H = (V, C)), |C| ≤ 49 = 7(Δ − 3).
-/

@[expose] public section
namespace K4D10G.Cell43
open SimpleGraph KGen K4D10C K4D10M K4D10G

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cell43_d10 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (hU : U.card = 4)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 3) : C.card ≤ 49 :=
  cell43_core G hC8 C hC hdeg U hU hT
    (fun _ e _ r E hr h1 h2 H hE hiso =>
      letI := Classical.decRel (edgeInducedGraph G C hC.1).Adj
      close7 (e := e) r E hr h1 h2 H hE hiso)
    (fun _ e _ r E hr h1 h2 H hE =>
      letI := Classical.decRel (edgeInducedGraph G C hC.1).Adj
      close6 (e := e) r E hr h1 h2 H hE)
    (fun _ e r hr H =>
      letI := Classical.decRel (edgeInducedGraph G C hC.1).Adj
      close8 (e := e) r 13 hr (Nat.le_refl _) (Nat.le_refl _) H)

end K4D10G.Cell43
end
