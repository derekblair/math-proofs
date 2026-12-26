import Lean
namespace PP12TypeOne

def shear (x : Nat) : Nat := Nat.xor x (x/2)
def tr (u g : Nat) : Nat :=
  Nat.xor u (if u<8 then g else g/2)
def mapVertex (b h j t off u : Nat) : Nat :=
  if u<8 then
    let k := u/4
    let x := u%4
    4*(Nat.xor k h)+(Nat.xor (if b==0 then x else shear x) (if k==0 then 0 else t))
  else
    let p := (u-8)/2
    let e := if off.testBit p then 1 else 0
    8+2*(Nat.xor p j)+Nat.xor (u%2) e
def data :=
  (List.range 2).flatMap fun b =>
  (List.range 2).flatMap fun h =>
  (List.range 2).flatMap fun j =>
  (List.range 4).flatMap fun t =>
  (List.range 4).map fun off => (b,h,j,t,off)
def unique (xs : List (List Nat)) : Bool :=
  match xs with
  | [] => true
  | x::ys => !(ys.contains x) && unique ys
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem normalizedMaps :
 (data.map (fun (b,h,j,t,c) => (List.range 12).map (mapVertex b h j t c))).length = 128 ∧
 unique (data.map (fun (b,h,j,t,c) => (List.range 12).map (mapVertex b h j t c))) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem commuteRelabel :
 data.all (fun (b,h,j,t,c) =>
    (List.range 12).all (fun u => (List.range 4).all (fun g =>
     mapVertex b h j t c (tr u g) ==
      tr (mapVertex b h j t c u) (if b==0 then g else shear g)))) = true := by decide

theorem sizeArithmetic :
 2199*128+1872*64+274*32+4*16 = 410112 ∧ 2199+1872+274+4 = 4349 := by decide

#print axioms PP12TypeOne.normalizedMaps
#print axioms PP12TypeOne.commuteRelabel
#print axioms PP12TypeOne.sizeArithmetic
end PP12TypeOne
