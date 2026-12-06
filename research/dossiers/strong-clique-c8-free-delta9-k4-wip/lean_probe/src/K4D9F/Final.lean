module

public import K4D9F.D5
import K4D9F.C43

/-!
K4D9F.Final — **Theorem 1 at k = 4, Δ = 9**: in a C8-free graph of maximum degree ≤ 9, every strong clique (set of edges,
pairwise at edge-distance ≤ 1, i.e. at distance ≤ 2 in the line graph) has at most 42 edges. Unconditional: D5 (`le42_of_cells1_43`) with cell (4,3)
(`K4D9F.openCell9_43`) closed (native, Neon review pending). Private import of K4D9F.C43.
-/

@[expose] public section

namespace K4D9F

open SimpleGraph KGen K4D10F

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem strongClique_le42_C8free_delta9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : C.card ≤ 42 :=
  le42_of_cells1_43 G hC8 C hC hdeg (openCell9_43 G hC8 C hC hdeg)

end K4D9F

end
