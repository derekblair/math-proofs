import Lean
namespace PP12Involution

-- Each fixed colour covers all moved vertices internally.
-- If k is odd it must consume a fixed edge from a moved pair.
theorem atLeastFour (k : Nat) (hK : 1 ≤ k)
    (hCap : k ≤ 6)
    (hNeighbour : k < 6 → 11 - 2*k ≤ 2*k - 1)
    (hOdd : k < 6 → k % 2 = 1 → 11 - 2*k ≤ k) :
    4 ≤ k := by
  by_cases h : 4 ≤ k
  · exact h
  · have ht : k < 6 := by omega
    have hn := hNeighbour ht
    have h3 : k = 3 := by omega
    have ho := hOdd ht (by omega)
    omega

theorem oddPacking (k x y : Nat) (h : k = x + 2*y) (ho : k % 2 = 1) : 1 ≤ x := by omega

theorem fourPacking (a b c : Nat) (hab : a ≥ b) (hbc : b ≥ c)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (hc : c % 2 = 0)
    (hs : a+b+c = 4) :
    (a,b,c) = (4,0,0) ∨ (a,b,c) = (2,2,0) := by
  by_cases h : a = 4
  · left
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    simp [h, hb0, hc0]
  · right
    have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    have hc0 : c = 0 := by omega
    simp [ha2, hb2, hc0]

def remainderTypes :=
 (List.range 2).flatMap fun a =>
   (List.range 3).flatMap fun b =>
     (List.range 5).filterMap fun c => if 4*a+2*b+c == 4 then some (a,b,c) else none

theorem orderEightRemainingTypes :
   remainderTypes = [(0,0,4),(0,1,2),(0,2,0),(1,0,0)] := by decide

#print axioms PP12Involution.orderEightRemainingTypes
#print axioms PP12Involution.atLeastFour
#print axioms PP12Involution.oddPacking
#print axioms PP12Involution.fourPacking
end PP12Involution
