import Std

namespace DoubleRare

def allPairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun u =>
    ((List.range 6).filter (u < ·)).map fun v => (u, v)

def sharedMissing : List (Nat × Nat) := [(0,1), (0,2), (0,3), (1,2), (1,3)]
def separateMissing : List (Nat × Nat) := [(0,1), (0,2), (0,3), (1,4), (1,5)]

def keep (missing : List (Nat × Nat)) : List (Nat × Nat) :=
  allPairs.filter (!missing.contains ·)

def cut (e : List (Nat × Nat)) (mask : Nat) : Nat :=
  (e.filter fun (u,v) => mask.testBit u != mask.testBit v).length

def cutsReliable (e : List (Nat × Nat)) (skip : List Nat) : Bool :=
  ((List.range 64).filter fun m =>
    m != 0 && m != 63 && !skip.contains m).all
    (fun m => 4 ≤ cut e m)

theorem shared_all_other_cuts : cutsReliable (keep sharedMissing) [1,2,4,8,62,61,59,55] = true := by decide
theorem separate_all_other_cuts : cutsReliable (keep separateMissing) [1,2,62,61] = true := by decide
theorem shared_rare_singletons :
    cut (keep sharedMissing) 1 = 2 ∧ cut (keep sharedMissing) 2 = 2 := by decide
theorem shared_degree_three :
    cut (keep sharedMissing) 4 = 3 ∧ cut (keep sharedMissing) 8 = 3 := by decide
theorem separate_rare_singletons :
    cut (keep separateMissing) 1 = 2 ∧ cut (keep separateMissing) 2 = 2 := by decide

def xor (x y : Fin 4) : Fin 4 := Fin.ofNat 4 (x.val ^^^ y.val)
def smul (b : Bool) (x : Fin 4) : Fin 4 := if b then x else 0

theorem two_same_kernel :
    ∀ (c : Fin 4) (u v : Bool), c = 0 ∨
      (xor (smul u c) (smul v c) = 0 ↔ u = v) := by decide

theorem two_distinct_kernel :
    ∀ (c d : Fin 4) (u v : Bool), c = 0 ∨ d = 0 ∨ c = d ∨
      (xor (smul u c) (smul v d) = 0 ↔ u = false ∧ v = false) := by decide

#print axioms shared_all_other_cuts
#print axioms separate_all_other_cuts
#print axioms two_same_kernel
#print axioms two_distinct_kernel

end DoubleRare
