import Std
namespace DifferentSingleton

def decode (w : Nat) (i : Nat) := (w >>> (2*i)) &&& 3

def liftWord (w : Nat) (labs : List Nat) : Nat :=
  let last := 1 ^^^ decode w 0 ^^^ decode w 1 ^^^ decode w 2 ^^^ decode w 3
  labs.zipIdx.foldl (fun q (l,i) =>
    q ||| ((if i=4 then last else decode w i) <<< (2*l))) 0

def encode (p v : Nat) : Nat :=
  (List.range 4).foldl (fun q i => q ||| ((((p >>> i) &&& 1)*2 + ((v >>> i) &&& 1)) <<< (2*i))) 0

def line (hor : Bool) (anchor : Nat) : List Nat :=
  (List.range 16).flatMap (fun i =>
    let p := if hor then i else anchor
    let v := if hor then anchor else i
    [encode p v, encode p (p ^^^ v)]) |>.eraseDups

def ts (p : Nat) (w : Nat) : Nat :=
  (List.range 6).foldl (fun q i =>
    let v := decode w i
    let c := if v=0 then 0 else if v=1 then p else if v=2 then 1 else p ^^^ 1
    q ||| (c <<< (2*i))) 0

def graft (S : List Nat) (m : Nat) : List Nat :=
  (S.flatMap (fun w => [ts 2 w ^^^ (3 <<< (2*m)), ts 3 w ^^^ (2 <<< (2*m))])).eraseDups

def actualContact (middle : Nat) (h k : Bool) (a b : Nat) : Bool :=
  let L := (line h a).map (fun w => liftWord w [1,2,3,4,5])
  let R := (line k b).map (fun w => liftWord w [0,2,3,4,5])
  let opposite := graft (graft (graft R 1) middle) 0
  L.any opposite.contains

theorem both_H :
    ([0,2] : List Nat).all (fun m => (List.range 16).all (fun a =>
      (List.range 16).all (fun b => actualContact m true true a b))) = true :=
  by native_decide

theorem at_singleton_one_H :
    (List.range 16).all (fun a => (List.range 16).all (fun b =>
      actualContact 0 true false a b)) = true := by native_decide


def cherry (i j : Nat) : List Nat :=
  [(2 <<< (2*i)) ||| (3 <<< (2*j)), (3 <<< (2*i)) ||| (2 <<< (2*j))]

def graftTwo (S : List Nat) (i j : Nat) : List Nat :=
  (S.flatMap (fun w => (cherry i j).flatMap (fun c =>
    [ts 2 w ^^^ ts 3 c, ts 3 w ^^^ ts 2 c]))).eraseDups

def twoContact (i j : Nat) (h k : Bool) (a b : Nat) : Bool :=
  let L := (line h a).map (fun w => liftWord w [1,2,3,4,5])
  let R := (line k b).map (fun w => liftWord w [0,2,3,4,5])
  let opposite := graft (graftTwo (graft R 1) i j) 0
  L.any opposite.contains

def modes := (List.range 16).flatMap (fun a => [(true,a),(false,a)])

theorem two_middle_intersects_singletons :
    ([(0,1),(0,2)] : List (Nat × Nat)).all (fun (i,j) =>
      modes.all (fun (h,a) => modes.all (fun (k,b) => twoContact i j h k a b))) = true :=
  by native_decide

theorem two_middle_two_H :
    (List.range 16).all (fun a => (List.range 16).all (fun b =>
      twoContact 2 3 true true a b)) = true :=
  by native_decide

end DifferentSingleton
