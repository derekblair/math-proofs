import MathProofs.Erdos151.RamseyTightChain
import MathProofs.Erdos151.RamseyFloorCascade

/-! Four empty extension searches give the three cap-six floors.
These calculations are independent of the order 19–21 catalogue. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

set_option maxRecDepth 65536
set_option maxHeartbeats 400000000

theorem empty19 : completions tight14 5 4 12 = [] := by decide +kernel
theorem empty20a : completions tight14 5 5 18 = [] := by decide +kernel
theorem empty20b : completions tight15 5 4 14 = [] := by decide +kernel
theorem empty21 : completions tight15 5 5 20 = [] := by decide +kernel

end Erdos151.ActiveCuts.RowMasks.CutSearch

noncomputable section
open scoped Classical
namespace Erdos151
namespace ActiveCuts.RowMasks.CutSearch

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
    {g : List ℕ} {d t : ℕ}

omit [Fintype V] in
theorem exclude_cut (h : Thin G S 6) (m : v ∈ S) (layout : ∃ f, Layout G (dual G S v) g f)
    (empty : completions g 5 d t = [])
    (num : (neighborsIn G S v).card = d)
    (budget : mass G S = mass G (dual G S v) + 2*(d+t)) : False := by
  obtain ⟨f,r⟩ := layout
  obtain ⟨ws,p,_,_,_,found⟩ := complete h m r num budget
  rw [empty] at found
  exact List.not_mem_nil found

theorem no19 (h : Thin G S 6) (n : S.card = 19) (e : mass G S = 72)
    (m : v ∈ S) (q : (dual G S v).card = 14) (c : mass G (dual G S v) = 40) : False := by
  have := dual_size (G := G) m
  exact exclude_cut h m (layout14 (h.away m) q c) empty19 (by omega) (by omega)

theorem no20a (h : Thin G S 6) (n : S.card = 20) (e : mass G S = 86)
    (m : v ∈ S) (q : (dual G S v).card = 14) (c : mass G (dual G S v) = 40) : False := by
  have := dual_size (G := G) m
  exact exclude_cut h m (layout14 (h.away m) q c) empty20a (by omega) (by omega)

theorem no20b (h : Thin G S 6) (n : S.card = 20) (e : mass G S = 86)
    (m : v ∈ S) (q : (dual G S v).card = 15) (c : mass G (dual G S v) = 50) : False := by
  have := dual_size (G := G) m
  exact exclude_cut h m (layout15 (h.away m) q c) empty20b (by omega) (by omega)

theorem no21 (h : Thin G S 6) (n : S.card = 21) (e : mass G S = 100)
    (m : v ∈ S) (q : (dual G S v).card = 15) (c : mass G (dual G S v) = 50) : False := by
  have := dual_size (G := G) m
  exact exclude_cut h m (layout15 (h.away m) q c) empty21 (by omega) (by omega)

end ActiveCuts.RowMasks.CutSearch

open ActiveCuts.RowMasks.CutSearch

theorem tight_six_floors : SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51 :=
  six_floors_of_extensions (fun h n e _ => no19 h n e) (fun h n e _ => no20a h n e)
    (fun h n e _ => no20b h n e) (fun h n e _ => no21 h n e)

namespace FloorCascade
variable {W : Type} [Fintype W] {A : SimpleGraph W} {T : Finset W}

theorem seven_bound (h : Thin A T 7) : 2 * bound 7 seven T.card ≤ mass A T :=
  atSeven tight_six_floors h

theorem eight_bound (h : Thin A T 8) : 2 * bound 8 eight T.card ≤ mass A T :=
  atEight tight_six_floors h

theorem nine_bound (h : Thin A T 9) : 2 * bound 9 nine T.card ≤ mass A T :=
  atNine tight_six_floors h

end FloorCascade
end Erdos151
