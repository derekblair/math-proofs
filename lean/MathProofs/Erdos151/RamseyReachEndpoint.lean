import MathProofs.Erdos151.RamseyReachLimits

/-! Apply the two-triple exclusion also at 131 edges. The same two
five-blank inventories now suffice over the entire long test. -/
open Finset
namespace Erdos151
namespace MarkSums
open Frozen

def reach131 := pairLoad131.filter fun z => decide (z ≠ (5,21,39))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem reach131_size : reach131.length = 30 ∧ reach131.Nodup := by decide +kernel

set_option synthInstance.maxSize 2048 in
theorem reduce_reach131 (test : EndpointTest 131 reach131) :
    EndpointTest 131 pairLoad131 := by
  intro X r out L inv listed
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv (List.mem_filter.mpr ⟨listed,decide_eq_true ?_⟩))
    intro eq
    exact SixPairs.exclude39 (fun a => (inv.1.1.1.1.1 a).1) ok (congrArg Prod.fst eq)
      (congrArg Prod.fst (congrArg Prod.snd eq)) (congrArg Prod.snd (congrArg Prod.snd eq))

end MarkSums
open MarkSums

theorem bound_from_reach_endpoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterReachLimits)
    (first : EndpointTest 131 reach131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_reach_limits G hk n h short sparse (reduce_reach131 first) second

end Erdos151
