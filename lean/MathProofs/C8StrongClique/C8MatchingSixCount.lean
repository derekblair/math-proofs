import MathProofs.C8StrongClique.C8SixAtlas
import MathProofs.C8StrongClique.Counting
import MathProofs.C8StrongClique.Normalization

namespace C8Skeleton

theorem normalized_support6 {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 12)
    (spokeH : ∀ j, j < 6 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < supportBank6.length ∧ ∃ c : Fin 12 ↪ V,
      (∀ a b : Fin 12, adj supportBank6[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 6, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) := by
  apply normalize_support G H spoke 6 bank6 supportBank6 support6_cases bank6_symm spokeH free
  exact middle_realized_bank G H spoke 6 (by decide) (by decide) inj spokeH sub strong free

end C8Skeleton

namespace C8Profile
open C8Skeleton C8Skeleton.Ports C8ActualIncidence Finset

/-- A support with at most seven possible roots pays at most seven more
edges per unit of extra degree. At six we check the residual sum directly. -/
theorem weighted {k d : ℕ} {g : Graph} (w : ℕ) (paths : List (ContactPath k))
    (hd : 6 ≤ d) (len : g.length = 2*k) (zero : OutsideZero (k := k) g)
    (hull : PortHull g w paths)
    (base : (∀ i : Fin (2*k), rowCount g i ≤ 7) ∧
      (∑ i : Fin (2*k), weightAt w i) ≤ 7 ∧
      (insideCand (k := k) g).card +
        (∑ i : Fin (2*k), weightAt w i * (7 - rowCount g i)) + 21 ≤ 7*7)
    (six : (∀ i : Fin (2*k), rowCount g i ≤ 6) →
      (insideCand (k := k) g).card +
        (∑ i : Fin (2*k), weightAt w i * (6 - rowCount g i)) ≤ 23) :
    Closed k g d := by
  intro V _ _ G H _ _ c S
  classical
  let : Fintype (Exterior c) := Fintype.ofFinite _
  have ineq := interior_le_insideCand c S.amb S.pair S.strong S.sub
  have port (u : Exterior c) (i : Fin (2*k)) (ha : H.Adj (c i) u.val) :
      w.testBit i.val = true :=
    port_must_be_weighted w paths hull zero len c u.val (fun j h => u.property ⟨j,h.symm⟩)
      S.amb S.pair S.sub S.strong S.free i ha
  have col (u : Exterior c) := column_of_allowed_ports c w u.val S.sub (port u)
  have rc (i : Fin (2*k)) := rowCount_chart c S.amb i
  rcases hd.eq_or_lt with rfl | high
  · have rows (i : Fin (2*k)) :
        (univ.filter fun u : Exterior c => G.Adj (c i) u.val).card ≤ 6 - rowCount g i := by
      simpa only [rc] using row_bound G c i 6 (S.cap _)
    have out := C8WeightedIncidence.weighted_incidence
      (fun i (u : Exterior c) => G.Adj (c i) u.val)
      (fun i (u : Exterior c) => H.Adj (c i) u.val)
      (weightAt w) (rowCount g) 6 col rows
    exact (total_le H c S.basic.1).trans ((Nat.add_le_add ineq out).trans (six S.row))
  · rw [tail_eq high]
    obtain ⟨rows, sumw, start⟩ := base
    apply C8ActualIncidence.edge_bound_of_base G H c (weightAt w)
      (base := 7) (core := (insideCand (k := k) g).card) (fun i => S.cap (c i)) S.basic.1 ineq col
      (fun i => by rw [rc]; exact rows i) high sumw
    simpa only [rc] using start

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def support6Weights : List Nat := [1365, 1365, 1365, 1365, 1365, 1365, 1373, 1365, 341, 341, 341, 1365, 341, 341]
def support6Paths : List (List (ContactPath 6)) := [
  [⟨0, 3, 849896460⟩, ⟨1, 2, 713441308⟩, ⟨1, 3, 847659036⟩, ⟨0, 5, 1420321292⟩, ⟨0, 7, 1990738444⟩, ⟨0, 9, 2561032716⟩, ⟨0, 11, 3129360908⟩],
  [⟨3, 5, 1418076220⟩, ⟨3, 4, 1250304060⟩, ⟨1, 2, 713441308⟩, ⟨0, 5, 1420321292⟩, ⟨0, 4, 1250304780⟩],
  [⟨1, 5, 1418076188⟩, ⟨4, 7, 1988235340⟩, ⟨4, 6, 1786908748⟩, ⟨0, 5, 1418076428⟩, ⟨3, 5, 1415712828⟩],
  [⟨3, 7, 1988370492⟩, ⟨3, 6, 1787043900⟩, ⟨1, 2, 677654556⟩, ⟨0, 2, 713442060⟩],
  [⟨3, 9, 2556698684⟩, ⟨3, 8, 2321817660⟩, ⟨1, 2, 677654556⟩, ⟨0, 2, 713442060⟩],
  [⟨3, 11, 3127124028⟩, ⟨1, 2, 677654556⟩, ⟨3, 10, 2825134140⟩, ⟨0, 2, 713442060⟩],
  [⟨0, 5, 1418080780⟩, ⟨1, 2, 677654556⟩, ⟨1, 3, 946085916⟩, ⟨0, 4, 1250308620⟩],
  [⟨1, 11, 3093569564⟩, ⟨0, 11, 3127394828⟩, ⟨1, 10, 2793676828⟩, ⟨0, 10, 2877702668⟩],
  [⟨3, 11, 3093561916⟩, ⟨2, 11, 3127394348⟩, ⟨9, 10, 2789345436⟩, ⟨8, 10, 2869314188⟩],
  [⟨5, 11, 3093431388⟩, ⟨4, 7, 1988829260⟩, ⟨5, 10, 2793538652⟩, ⟨4, 6, 1790451788⟩, ⟨8, 10, 2871410828⟩, ⟨9, 10, 2789345436⟩],
  [⟨7, 11, 3091334780⟩, ⟨9, 10, 2789345436⟩, ⟨6, 11, 3125289068⟩, ⟨8, 10, 2873499788⟩],
  [⟨0, 3, 849773580⟩, ⟨1, 2, 711475228⟩, ⟨1, 3, 847659036⟩, ⟨0, 2, 714630156⟩],
  [⟨1, 11, 3093569564⟩, ⟨0, 11, 3125305868⟩, ⟨7, 10, 2759984764⟩, ⟨6, 10, 2877562988⟩],
  [⟨3, 11, 3093561916⟩, ⟨7, 10, 2759984764⟩, ⟨2, 11, 3125305388⟩, ⟨6, 10, 2877562988⟩]
]

theorem sixClosed {d : ℕ} (hd : 6 ≤ d) (j : Fin 14) :
    Closed 6 supportBank6[j.val]! d := by
  apply weighted support6Weights[j.val]! support6Paths[j.val]! hd
  all_goals fin_cases j <;> decide +kernel

end C8Profile
