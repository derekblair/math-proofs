import Std
namespace TriangleSquareDomination
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- The local color choice after shortcutting a deleted red-cycle vertex.
theorem missingColor (p q : Fin 3) (h : p ≠ q) :
    ∃ c : Fin 3, c ≠ p ∧ c ≠ q := by
  have hval : p.val ≠ q.val := fun e => h (Fin.ext e)
  have ht : 3 - p.val - q.val < 3 := by omega
  refine ⟨⟨3 - p.val - q.val, ht⟩, ?_, ?_⟩ <;> intro e <;> have hv := congrArg Fin.val e <;> simp at hv <;> omega

theorem rainbowColor (a b c k : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    k = a ∨ k = b ∨ k = c := by
  omega

-- Vertex bit lists enumerate independent sets of a path by recursion.
def pathMasks : Nat → List Nat
  | 0 => [0]
  | 1 => [0,1]
  | n+2 => (pathMasks (n+1)).map (fun s => 2*s) ++
           (pathMasks n).map (fun s => 4*s+1)
def cycleMasks (n : Nat) : List Nat :=
  (pathMasks n).filter (fun s => s != 0 && !(s.testBit 0 && s.testBit (n-1)))

def blueMask : List Nat :=
 [40960,264,1040,66,1028,4224,264,4128,66,81920,20,81920,160,32769,2560,8193,2560]
def weak (s : Nat) : Bool :=
  (List.range 17).all fun j =>
    !(s.testBit ((j+1)%17) || s.testBit ((j+16)%17)) ||
    ((s &&& (blueMask[j]!)) != 0)

theorem independent_count : (cycleMasks 17).length = 3570 := by decide

theorem no_weak_certificate : (cycleMasks 17).all (fun s => !weak s) = true := by decide

#print axioms missingColor
#print axioms rainbowColor
#print axioms independent_count
#print axioms no_weak_certificate
end TriangleSquareDomination
