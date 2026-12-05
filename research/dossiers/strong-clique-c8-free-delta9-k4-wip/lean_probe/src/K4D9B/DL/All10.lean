module

public import K4D9B.DL.Bridge
public import Mathlib.Tactic.IntervalCases
import K4D9B.DL.N10D4
import K4D9B.DL.N10D5
import K4D9B.DL.N10D6
import K4D9B.DL.N10D7
import K4D9B.DL.N10D8
import K4D9B.DL.N10D9

/-! K4D9B.DL.All10 — **DeltaLe3 for 10 vertices** (B3 item 5; native, Neon review pending): the trees N10D4..N10D9 and the bridge `dl_false`. -/

@[expose] public section
namespace K4D9B.DL
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem refs10 : ∀ D, 4 ≤ D → D ≤ 9 → Ref 10 D 0 (starL (List.range' 1 D)) (starL (List.range' (D + 1) (10 - 1 - D))) := by
  intro D h4 hD
  interval_cases D
  · exact K4D9B.DL.N10D4.top'
  · exact K4D9B.DL.N10D5.top'
  · exact K4D9B.DL.N10D6.top'
  · exact K4D9B.DL.N10D7.top'
  · exact K4D9B.DL.N10D8.top'
  · exact K4D9B.DL.N10D9.top'

open Classical in
/-- **DeltaLe3(10)**: some vertex of `Q` has at most 3 `C`-neighbours in `Q` -/
theorem deltaLe3_10 (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) (Q : Finset V) (hQ : Q.card = 10) :
    ∃ v ∈ Q, (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card ≤ 3 := by
  by_contra h
  push_neg at h
  exact dl_false 10 (by decide) (by decide) G hC8 C hC hsp Q hQ 0 (Nat.zero_le _) 4 (by decide) 9
    (fun v hv => by have := cdeg_le_card G C hC Q v hv; omega) (fun D _ h4 hD _ => refs10 D h4 hD) (fun v hv => h v hv)

end K4D9B.DL
end
