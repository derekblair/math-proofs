import Lean
namespace FanoDoubleCone
set_option maxHeartbeats 0
def bm : List Nat := [1797120, 1769904, 28080, 1497600, 1331590, 166790, 898560, 110646, 788022, 950632, 811333, 188461, 1409240, 101573, 1313821, 15080, 1585347, 1575467, 22360, 198467, 217115]
def linkCerts : List (List Nat) := [[10, 14, 20, 16, 13, 11, 17, 19], [4, 8, 19, 16, 7, 5, 17, 20], [4, 7, 13, 10, 8, 5, 11, 14], [9, 17, 20, 12, 15, 11, 14, 18], [1, 8, 18, 12, 7, 2, 14, 20], [1, 7, 15, 9, 8, 2, 11, 17], [9, 15, 13, 10, 18, 12, 16, 19], [1, 5, 15, 12, 4, 2, 13, 16], [1, 4, 18, 9, 5, 2, 10, 19], [3, 17, 19, 6, 15, 5, 8, 18], [0, 14, 18, 6, 13, 2, 8, 19], [0, 13, 15, 3, 14, 2, 5, 17], [3, 15, 7, 4, 18, 6, 16, 20], [0, 11, 15, 6, 10, 2, 7, 16], [0, 10, 18, 3, 11, 2, 4, 20], [3, 11, 13, 6, 9, 5, 7, 12], [0, 13, 7, 1, 19, 6, 12, 20], [0, 11, 5, 1, 20, 3, 9, 19], [3, 9, 8, 4, 12, 6, 10, 14], [0, 10, 8, 1, 16, 6, 9, 17], [0, 14, 4, 1, 17, 3, 12, 16]]
def square : List Nat := [0, 10, 2, 11]
def u : Nat := 13
def v : Nat := 14
def adj (u v : Nat) : Bool := (bm.getD u 0).testBit v

def wagner (u v : Nat) : Bool :=
  let k := (u+8-v)%8
  k==1 || k==4 || k==7

def wagnerAt (x : Nat) : Bool :=
  let p := linkCerts.getD x []
  p.length==8 &&
  ((List.range 21).all fun y => adj x y == p.contains y) &&
  ((List.range 8).all fun i => (List.range 8).all fun j =>
    (if i==j then true else p.getD i 0 != p.getD j 0) &&
    (adj (p.getD i 0) (p.getD j 0) == wagner i j))

def inducedSquare : Bool :=
  ((List.range 4).all fun i => (List.range 4).all fun j =>
    let k := (i+4-j)%4
    adj (square.getD i 0) (square.getD j 0) == (k==1 || k==3))

theorem all_locally_wagner : (List.range 21).all wagnerAt = true := by decide

theorem two_cones :
    inducedSquare && (u != v) &&
      (square.all fun x => adj u x && adj v x) = true := by decide

#print axioms all_locally_wagner
#print axioms two_cones
end FanoDoubleCone
