import Lean

namespace SixMarkAnchor

def choosePositions (letters : List Nat) (protectedSites : List Bool) : List Nat :=
  ((letters.zip protectedSites).filter (fun p => p.2)).map Prod.fst

/-- Preserve the ordered label word of the cut certificate. -/
def Preserve (oldWord newWord : List Nat) (oldProtect newProtect : List Bool) : Prop :=
   choosePositions oldWord oldProtect = choosePositions newWord newProtect

theorem moveAnchorComposes (a b c : List Nat) (p q r : List Bool)
    (h : Preserve a b p q) (j : Preserve b c q r) : Preserve a c p r :=
   Eq.trans h j

theorem oddAnchorCount (r : Nat) :
    11*(r+1)+r ≤ 6*(2*r+1)+9 := by omega

theorem evenAnchorCount (r : Nat) :
    11*r+r+9 = 6*(2*r)+9 := by omega

theorem physicalKernelCount :
    2*(18+6*72+9*17)+2 = 1208 := by decide

#print axioms SixMarkAnchor.oddAnchorCount
#print axioms SixMarkAnchor.evenAnchorCount
#print axioms SixMarkAnchor.physicalKernelCount
end SixMarkAnchor
