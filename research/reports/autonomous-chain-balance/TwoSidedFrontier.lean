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

def two (edges : List (Nat × Nat)) : Nat :=
  countOrders #[0,0,0,1,9,25,7,127,63,511,319,59,2107,2047,16383,7679] [0,3,4,5,11,12,15] [1,6,7,9,14] [2,8,10,13] edges

def mixed (edges : List (Nat × Nat)) : Nat :=
  countOrders #[0,1,1,7,5,3,39,103,111,495,1007,247,2559,8191,6655,23551,65535,56319] [0,5,6,7,12,14,17] [1,3,8,9,10,13,16] [2,4,11,15] edges

theorem two_literal_counts :
  two [] = 36675 ∧
  two [(5,6)] = 24705 ∧
  two [(6,11)] = 26250 ∧
  two [(6,8)] = 25535 ∧
  two [(1,4)] = 25218 ∧
  two [(2,4)] = 24489 := by decide

theorem mixed_literal_counts :
  mixed [] = 13015 ∧
  mixed [(7,8)] = 8897 ∧
  mixed [(8,12)] = 13015 ∧
  mixed [(8,11)] = 9751 ∧
  mixed [(3,7)] = 10204 ∧
  mixed [(4,7)] = 8922 := by decide

theorem conditional_group_product_fails :
    mixed [(7,8),(8,12),(8,11),(3,7),(4,7)] *
      mixed [(7,8)] <
    mixed [(7,8),(8,12),(8,11)] * mixed [(7,8),(3,7),(4,7)] := by decide

#print axioms two_literal_counts
#print axioms mixed_literal_counts
#print axioms conditional_group_product_fails
