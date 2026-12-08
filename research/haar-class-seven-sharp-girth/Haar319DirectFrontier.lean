import Haar319DirectTree
import Haar319TreeDecode

namespace Haar319Row

abbrev DirectNode := (Bool × Row7) × Nat × Nat

def directFrontier (s : Bool × Row7) (prev index : Nat) : Nat → List DirectNode
  | 0 => [(s,prev,index)]
  | d+1 =>
    let c0 := nextPort prev 0
    let c1 := nextPort prev 1
    directFrontier (directPort s c0) c0 (2*index) d ++
      directFrontier (directPort s c1) c1 (2*index+1) d

theorem directTree_split (shift whereAt : Nat → Nat) (s : Bool × Row7)
    (prev index d k : Nat) :
    directTree shift whereAt s prev index (d+k) =
      (directFrontier s prev index d).all
        (fun n => directTree shift whereAt n.1 n.2.1 n.2.2 k) := by
  induction d generalizing s prev index with
  | zero => simp [directFrontier]
  | succ d ih => simp [directFrontier,directTree,Nat.succ_add,List.all_append,ih]

def directInit : Bool × Row7 := (true, ⟨0,0,0,0,0,0,0⟩)

theorem fullDirectTree_implies (shift whereAt : Nat → Nat)
    (h : ∀ c : Nat, c < 3 →
      directTree shift whereAt (directPort directInit c) c c 21 = true) :
    check shift whereAt (List.range M) = true := by
  apply fullTreeCheck_implies_check
  apply List.all_eq_true.mpr
  intro c hc
  have ht := h c (List.mem_range.mp hc)
  rw [directTree_eq] at ht
  have hinit : directInit.2.toArray = initState.2 := by decide +kernel
  have hside : directInit.1 = initState.1 := rfl
  simpa only [directPort, applyPort, directMove_array, hinit, hside] using ht

theorem fullDirectFrontier_implies (shift whereAt : Nat → Nat) (d k : Nat)
    (depth : d+k = 21)
    (h : ∀ c : Nat, c < 3 → ∀ n ∈ directFrontier (directPort directInit c) c c d,
      directTree shift whereAt n.1 n.2.1 n.2.2 k = true) :
    check shift whereAt (List.range M) = true := by
  apply fullDirectTree_implies
  intro c hc
  rw [← depth, directTree_split]
  exact List.all_eq_true.mpr (h c hc)

#print axioms directTree_split
#print axioms fullDirectFrontier_implies
end Haar319Row
