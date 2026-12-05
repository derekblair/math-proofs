module

public import K4D9B.Cnt
public import K4D9B.Bank9
public import K4D9R.PureMath

/-!
K4D9B.B379 — the `[4,1]` 9-vertex closure (DESIGN_REST_NEON §8(b); native, Neon review pending): a 7-sparse 9-set with
≥ 22 C-edges is Bank9 rep 379, which contains K5 on labels 0..4, so no disjoint C-triangle exists (`k5m_k3`).
-/

@[expose] public section
namespace K4D9B.B379t
open scoped Classical
open SimpleGraph KGen K4D10M K4D10F K4D10S.CS K4D9B K4D9B.L K4D9B.St

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem b379 : bank9.all (fun T => decide (ecnt 9 T < 22) || T == 2382012915079184588394317268263402013182) = true := by decide +kernel

theorem k5_379 : ∀ i < 5, ∀ j < 5, i ≠ j → has 2382012915079184588394317268263402013182 i j = true := by decide +kernel


end K4D9B.B379t
end
