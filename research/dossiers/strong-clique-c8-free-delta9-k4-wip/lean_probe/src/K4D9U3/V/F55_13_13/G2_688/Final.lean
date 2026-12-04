module

public import K4D9R.TwoK4

/-! K4D9U3.V.F55_13_13.G2_688.Final — (3,4) vector 171 (`55/13_13/F2/[6, 8, 8]`, Q = K5 ⊔ K5) refuted directly by the
structural lemma `K4D9R.not_hyp_twoK4` (two disjoint K4's {0,1,2,3}, {5,6,7,8} in C[Q]); replaces the >1.4M-leaf recL7 tree
(BRAIN_171 Route A; native, Neon review pending). -/

@[expose] public section
namespace K4D9U3.V.F55_13_13.G2_688
open SimpleGraph K4D9C3 K4D9U3 K4D9R

theorem not_hyp {V : Type*} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]
    {uu e : Nat → V} : ¬ Hyp G C uu e 10 [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4),
      (5, 6), (5, 7), (6, 7), (5, 8), (6, 8), (7, 8), (5, 9), (6, 9), (7, 9), (8, 9)] [(0, 1), (0, 2)] [6, 8, 8] :=
  not_hyp_twoK4 0 1 2 3 5 6 7 8 (by decide) (by decide) (by decide) (by decide)

end K4D9U3.V.F55_13_13.G2_688
end
