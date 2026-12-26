import TwoFactorFiniteLocal
open Finset GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
def anchorRestEdges (n:ℕ):Finset (Fin n×Fin n):=univ.filter fun p=>3≤p.1.val∧p.1<p.2
def anchorA (a b r:ℕ) (E:Finset (Fin n×Fin n)) (x y:Fin n) : Bool :=
  let i:=min x.val y.val
  let j:=max x.val y.val
  decide ((i < j) ∧ ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨
    (i = 1 ∧ 3 ≤ j ∧ (j < 3+a ∨ 3+a+b+r ≤ j)) ∨
    (i = 2 ∧ 3+a ≤ j ∧ (j < 3+a+b ∨ 3+a+b+r ≤ j)) ∨
    ((3 ≤ i) ∧ edgeLabel x y ∈ E)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor8_2211:∀ E : ((anchorRestEdges 8).powerset), E.val.card≤3→¬localTwoFactorConditions (anchorA 2 2 1 E.val):=by decide +kernel
#print axioms anchor8_2211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor8_1221:∀ E : ((anchorRestEdges 8).powerset), E.val.card≤4→¬localTwoFactorConditions (anchorA 1 2 2 E.val):=by decide +kernel
#print axioms anchor8_1221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor8_1122:∀ E : ((anchorRestEdges 8).powerset), E.val.card≤3→¬localTwoFactorConditions (anchorA 1 1 2 E.val):=by decide +kernel
#print axioms anchor8_1122
end ShapeReduction
