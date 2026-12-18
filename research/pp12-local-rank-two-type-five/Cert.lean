import Lean
namespace PP12TypeFive

def ab (x : Nat) : Nat := x/2 + 2*(x%2)
def tr (u g : Nat) : Nat :=
  Nat.xor u (if u<4 then g else if u<8 then g/2 else g%2)
def mapVertex (s a b off u : Nat) : Nat :=
  if u<4 then if s==0 then u else ab u
  else
    let grp := (u-4)/4
    let j := ((u-4)%4)/2
    let t := u%2
    let x := if grp==0 then a else b
    let e := if off.testBit (2*grp+j) then 1 else 0
    4+4*(Nat.xor grp s)+2*(Nat.xor j x)+(Nat.xor t e)
def data :=
  (List.range 2).flatMap fun s =>
  (List.range 2).flatMap fun a =>
  (List.range 2).flatMap fun b =>
  (List.range 16).map fun off => (s,a,b,off)
def unique (xs : List (List Nat)) : Bool :=
  match xs with
  | [] => true
  | x::ys => !(ys.contains x) && unique ys

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem normalizedMaps :
 (data.map (fun (s,a,b,c) => (List.range 12).map (mapVertex s a b c))).length = 128 ∧
 unique (data.map (fun (s,a,b,c) => (List.range 12).map (mapVertex s a b c))) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem commuteRelabel :
 data.all (fun (s,a,b,c) =>
    (List.range 12).all (fun u => (List.range 4).all (fun g =>
     mapVertex s a b c (tr u g) ==
      tr (mapVertex s a b c u) (if s==0 then g else ab g)))) = true := by decide

theorem sizeArithmetic :
 216*128+708*64+240*32 = 80640 ∧ 216+708+240 = 1164 := by decide

#print axioms PP12TypeFive.normalizedMaps
#print axioms PP12TypeFive.commuteRelabel
#print axioms PP12TypeFive.sizeArithmetic
end PP12TypeFive
