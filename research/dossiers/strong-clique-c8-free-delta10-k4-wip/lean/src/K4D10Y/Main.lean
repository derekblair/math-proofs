module

public import K4D10Y.Stmt
public import K4D10Y.I.Frame
public import K4D10Y.I.C25
public import K4D10Y.I.C34
public import K4D10Y.I.C42
public import K4D10Y.I.C51
public import K4D10Y.I.C52
public import K4D10Y.I.C6
public import K4D10Y.I.C70

/-!
K4D10Y.Main — Theorem 1 at Δ = 10 (k = 4, bound 7(Δ − 3) = 49) assembled from the cells, **conditional on `Big34_9`**
(the (3,4) sub-case with one 9-vertex exterior component; the 8-vertex one is K4D10Y.Q8; native, Neon review pending). Every other cell is closed:
(2,5) Cell25, (3,4) except Big34 Cell34, (4,2)/(5,0) Small, (4,3) Cell43, (5,1) Cell51, (5,2) V.Graph,
(6,0)/(6,1) X.Graph, (7,0) W.Graph; the rest by the frame (K4D10F.MainC.le49_of_cells). The cells are imported through the thin
interfaces K4D10Y.I.* (private imports), so this module loads only their statement closure (VERDICT6 E1).
-/

@[expose] public section
namespace K4D10Y
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 1 at Δ = 10, conditional on `Big34_9`.** -/
theorem le49_of_big9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (h9 : Big34_9 G C hC) : C.card ≤ 49 :=
  I.le49 G hC8 C hC hdeg (I.c25 G hC8 C hC hdeg) (I.c34 G hC8 C hC hdeg h9) (I.c42 G hC8 C hC hdeg)
    (I.c50 G hC8 C hC hdeg) (I.c51 G hC8 C hC hdeg) (I.c52 G hC8 C hC hdeg) (I.c60 G hC8 C hC hdeg)
    (I.c61 G hC8 C hC hdeg) (I.c70 G hC8 C hC hdeg)

end K4D10Y
end
