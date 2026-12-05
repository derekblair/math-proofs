module

public import K4D9B.DL.BridgeL
public import Mathlib.Tactic.IntervalCases
import K4D9B.DL.N12D6
import K4D9B.DL.N12D7
import K4D9B.DL.N12D8
import K4D9B.DL.N12D9

/-! K4D9B.DL.All12 — **DeltaLe(4) for 12 vertices** (B3 item 7; native, Neon review pending): the trees N12D6..N12D9 (min-degree threshold 5, e ≥ 31) and the bridge `dlL_false`. -/

@[expose] public section
namespace K4D9B.DL
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem refs12 : ∀ D, 6 ≤ D → D ≤ 9 → RefL 12 5 D 31 (starL (List.range' 1 D)) (starL (List.range' (D + 1) (12 - 1 - D))) := by
  intro D h4 hD
  interval_cases D
  · exact K4D9B.DL.N12D6.top'
  · exact K4D9B.DL.N12D7.top'
  · exact K4D9B.DL.N12D8.top'
  · exact K4D9B.DL.N12D9.top'

open Classical in
/-- **DeltaLe(4) on 12 vertices** (with `e(C[Q]) ≥ 31` and `Δ(G) ≤ 9`): some vertex of `Q` has at most 4 `C`-neighbours in `Q` -/
theorem deltaLe_12 (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) (Q : Finset V) (hQ : Q.card = 12) (hE : 31 ≤ (inK C Q).card) :
    ∃ v ∈ Q, (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card ≤ 4 := by
  by_contra h
  push_neg at h
  exact dlL_false 12 5 (by decide) (by decide) (by decide) G hC8 C hC hsp Q hQ 31 hE 6 (by decide) 9
    (fun v _ => (cdeg_le_degree G C hC Q v).trans (hdeg v)) (fun D _ h4 hD _ => refs12 D h4 hD) (fun v hv => h v hv)

end K4D9B.DL
end
