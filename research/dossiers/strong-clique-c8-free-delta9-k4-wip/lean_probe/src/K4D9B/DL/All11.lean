module

public import K4D9B.DL.Bridge
public import Mathlib.Tactic.IntervalCases
import K4D9B.DL.N11D4
import K4D9B.DL.N11D5
import K4D9B.DL.N11D6
import K4D9B.DL.N11D7
import K4D9B.DL.N11D8
import K4D9B.DL.N11D9

/-! K4D9B.DL.All11 — **DeltaLe3 for 11 vertices** (B3 item 5; native, Neon review pending): the trees N11D4..N11D9 and the bridge `dl_false`. -/

@[expose] public section
namespace K4D9B.DL
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem refs11 : ∀ D, 4 ≤ D → D ≤ 9 → Ref 11 D 25 (starL (List.range' 1 D)) (starL (List.range' (D + 1) (11 - 1 - D))) := by
  intro D h4 hD
  interval_cases D
  · exact K4D9B.DL.N11D4.top'
  · exact K4D9B.DL.N11D5.top'
  · exact K4D9B.DL.N11D6.top'
  · exact K4D9B.DL.N11D7.top'
  · exact K4D9B.DL.N11D8.top'
  · exact K4D9B.DL.N11D9.top'

open Classical in
/-- **DeltaLe3(11)** (with `e(C[Q]) ≥ 25` and `Δ(G) ≤ 9`): some vertex of `Q` has at most 3 `C`-neighbours in `Q` -/
theorem deltaLe3_11 (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) (Q : Finset V) (hQ : Q.card = 11) (hE : 25 ≤ (inK C Q).card) :
    ∃ v ∈ Q, (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card ≤ 3 := by
  by_contra h
  push_neg at h
  exact dl_false 11 (by decide) (by decide) G hC8 C hC hsp Q hQ 25 hE 4 (by decide) 9
    (fun v _ => (cdeg_le_degree G C hC Q v).trans (hdeg v)) (fun D _ h4 hD _ => refs11 D h4 hD) (fun v hv => h v hv)

end K4D9B.DL
end
