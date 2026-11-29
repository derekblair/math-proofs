import Mathlib.Tactic

namespace Integrity5GapEvents

def members (off role : Nat) : List Nat := if role == 1 then [off] else [off,off+1]
def item (off role : Nat) : Nat := if role == 2 then off+1 else off

def insertAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (insertAll x ys).map (List.cons y)

def perm : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (perm xs).flatMap (insertAll x)

def localOrders (a b : Nat) : List (List Nat) :=
  (perm (members 0 a ++ members 2 b)).filter fun L =>
    (a == 1 || L.idxOf 0 < L.idxOf 1) &&
    (b == 1 || L.idxOf 2 < L.idxOf 3)

def sixTimes (a b : Nat) : Nat :=
  let W := localOrders a b
  ((W.filter fun L => L.idxOf (item 0 a) < L.idxOf (item 2 b)).length * 6) / W.length

theorem exact_six_scaled_same_gap :
    (List.range 3).map (fun a => (List.range 3).map (sixTimes a)) =
      [[3,4,5],[2,3,4],[1,2,3]] := by decide

theorem exact_divisible :
    ((List.range 3).flatMap fun a => (List.range 3).map fun b => (a,b)).all
      (fun (a,b) => ((localOrders a b).filter (fun L => L.idxOf (item 0 a) < L.idxOf (item 2 b))).length * 6
        == sixTimes a b * (localOrders a b).length) = true := by decide

#print axioms exact_six_scaled_same_gap
#print axioms exact_divisible
end Integrity5GapEvents
