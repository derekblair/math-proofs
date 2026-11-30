import Lean
namespace PP12TypeZero

def bases : List (Nat × Nat) :=
 [(1,2),(1,3),(2,1),(2,3),(3,1),(3,2)]
def blocks : List (List Nat) :=
 [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def lin (a b u : Nat) : Nat :=
  if u==0 then 0 else if u==1 then a else if u==2 then b else Nat.xor a b
def perm (a b : Nat) (p : List Nat) (x y u : Nat) : Nat :=
  let i := u/4
  let k := if i==0 then 0 else if i==1 then x else y
  4*(p[i]?.getD 0) + Nat.xor (lin a b (u%4)) k
def parameters :=
  bases.flatMap fun (a,b) =>
  blocks.flatMap fun p =>
  (List.range 4).flatMap fun x =>
  (List.range 4).map fun y => (a,b,p,x,y)
set_option maxRecDepth 100000 in
theorem normalizedMapCount : parameters.length = 576 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem recoveredParameters :
 parameters.all (fun (a,b,p,x,y) =>
  let f := perm a b p x y
  ([f 0/4,f 4/4,f 8/4]==p) && (f 1%4==a) && (f 2%4==b) &&
  (f 4%4==x) && (f 8%4==y)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem translationIntertwining :
 parameters.all (fun (a,b,p,x,y) =>
  let f := perm a b p x y
  (List.range 12).all (fun u => (List.range 4).all (fun g =>
    f (Nat.xor u g) == Nat.xor (f u) (lin a b g)))) = true := by decide

theorem censusArithmetic :
 11679*576+1575*288+13*192+43*144+22*96+9*48 = 7191936 ∧
 13341*576-7191936 = 492480 ∧ 11679*576 = 6727104 := by decide

#print axioms PP12TypeZero.normalizedMapCount
#print axioms PP12TypeZero.recoveredParameters
#print axioms PP12TypeZero.translationIntertwining
#print axioms PP12TypeZero.censusArithmetic
end PP12TypeZero
