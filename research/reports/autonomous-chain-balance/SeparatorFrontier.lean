import Std

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def bit (i : Nat) : Nat := 2 ^ i

/-- Orders are counted by the three chain-prefix coordinates.
    A flagged pair appends one order relation, not a conditioning weight. -/
def countOrders (d : Array Nat) (a b c : List Nat)
    (newEdges : List (Nat × Nat)) : Nat := Id.run do
  let mut D := d
  for (x,y) in newEdges do
    D := D.set! y (D[y]! ||| bit x)
  let A := a.toArray
  let B := b.toArray
  let C := c.toArray
  let sb := C.size + 1
  let sa := (B.size + 1) * sb
  let size := (A.size + 1) * sa
  let mut dp := (Array.replicate size 0).set! 0 1
  let aMasks := ((a.scanl (fun s x => s ||| bit x) 0).toArray)
  let bMasks := ((b.scanl (fun s x => s ||| bit x) 0).toArray)
  let cMasks := ((c.scanl (fun s x => s ||| bit x) 0).toArray)
  for i in List.range (A.size + 1) do
    for j in List.range (B.size + 1) do
      for k in List.range (C.size + 1) do
        let h := i*sa+j*sb+k
        let x := dp[h]!
        if x != 0 then
          let m := aMasks[i]! ||| bMasks[j]! ||| cMasks[k]!
          for (u,v) in [(A[i]?,sa),(B[j]?,sb),(C[k]?,1)] do
            if let some w := u then
              let pred := D[w]!
              if (m &&& pred) == pred then
                dp := dp.set! (h+v) (dp[h+v]!+x)
  return dp[size-1]!

def sepSmall (es : List (Nat × Nat)) : Nat :=
  countOrders #[0,1,3,7,15,31,191,1,143,255,255] [1,2,3,4,5,6,9] [7,8] [0,10] es

def tail12 (es : List (Nat × Nat)) : Nat :=
  countOrders #[0,0,0,4,3,12,46,19,19,275,895,147] [0,8,9] [1,4,7,11] [2,3,5,6,10] es

theorem separator_quarter_fails :
    sepSmall [] = 66 ∧
    sepSmall [(6,8)] = 36 ∧
    sepSmall [(8,9)] = 48 ∧
    sepSmall [(8,10)] = 48 ∧
    sepSmall [(7,4)] = 48 ∧
    sepSmall [(0,4)] = 66 ∧
    sepSmall [(7,4),(6,8)] = 24 := by decide

theorem upper_winner_need_not_first_third :
    tail12 [] = 5412 ∧
    tail12 [(1,0)] = 2726 ∧ tail12 [(1,2)] = 2709 ∧
    tail12 [(1,0),(1,2)] = 1708 ∧ 3 * 1708 < (5412 : Nat) := by decide

/-- Count form of the t>=4 exclusion: scale lower good words by e(U-b). -/
theorem separator_at_most_three (D F S G t : Nat)
    (hp : 2*S < F) (hupper : F < 4*D)
    (hlower : 9*D < 25*G) (hslot : D + (t-1)*G ≤ S) : t ≤ 3 := by
  by_cases ht : t ≤ 3
  · exact ht
  · have hm : 3*G ≤ (t-1)*G := Nat.mul_le_mul_right G (by omega)
    omega

/-- In the t=3 case the tail ratio is strictly above 86/25. -/
theorem three_requires_large_tail (D F S G : Nat)
    (hp : 2*S < F) (hlower : 9*D < 25*G)
    (hslot : D + 2*G ≤ S) : 86*D < 25*F := by omega

#print axioms separator_quarter_fails
#print axioms upper_winner_need_not_first_third
#print axioms separator_at_most_three
#print axioms three_requires_large_tail
