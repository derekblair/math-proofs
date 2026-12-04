import Std
namespace PlanarRimCover
def attach : Array (Array Nat) := #[#[3,13,14],#[5,8,11],#[0,10,12],#[1,7,9],#[2,4,6]]
def ro : Array (Array Nat) := #[#[14,1,17],#[0,2,18],#[1,3,19],#[15,4,2],#[3,5,19],#[16,6,4],#[5,7,19],#[6,8,18],#[16,9,7],#[8,10,18],#[9,11,17],#[16,12,10],#[11,13,17],#[15,14,12],#[15,0,13],#[14,13,3],#[11,8,5],#[0,10,12],#[1,7,9],#[2,4,6]]
def fs : Array (Array Nat) := #[#[0,14,13,12,17],#[0,1,2,3,15,14],#[0,17,10,9,18,1],#[1,18,7,6,19,2],#[2,19,4,3],#[3,4,5,16,11,12,13,15],#[4,19,6,5],#[5,6,7,8,16],#[7,18,9,8],#[8,9,10,11,16],#[10,17,12,11],#[13,14,15]]
def v (u w : Nat) : Int :=
 if (u==11 && w==12)||(u==15 && w==13) then 1
 else if (u==12 && w==11)||(u==13 && w==15) then -1 else 0
def succ (u w : Nat) : Nat :=
 let j := ((List.range 3).find? fun j => ro[w]![j]! == u).getD 0
 ro[w]![(j+1)%3]!
def darts (f : Array Nat) : List (Nat × Nat) :=
 (List.range f.size).map fun i => (f[i]!,f[(i+1)%f.size]!)
def faceCheck (f : Array Nat) : Bool :=
 (List.range f.size).all fun i =>
  let a := f[i]!
  let b := f[(i+1)%f.size]!
  let c := f[(i+2)%f.size]!
  (List.range 3).any (fun j => ro[a]![j]! == b) && (succ a b == c)
def fv (f : Array Nat) : Int := ((darts f).map fun (u,w) => v u w).sum
theorem rotation_verified :
 (fs.toList.all faceCheck = true) ∧
 (fs.toList.flatMap darts).Nodup ∧
 (fs.toList.flatMap darts).length = 60 ∧
 fs.toList.map fv = [0,0,0,0,0,0,0,0,0,0,-1,1] := by decide

def interval (a k : Nat) : List Nat := (List.range k).map fun j => (a+j)%15
def localCuts (a k : Nat) : Bool :=
 let I := interval a k
 let c := attach.toList.map fun T => (T.toList.filter I.contains).length
 let ct := (c.filter fun n => (n==1)||(n==2)).length
 let sz := k+(c.filter fun n => decide (2≤n)).length
 decide (ct≥1) && (!(ct==1 && decide (1<sz ∧ sz<19)) || 
                       (a==13 && k==2)||(a==0 && k==13))
theorem cut_intervals_verified :
 ((List.range 15).all fun a => (List.range 14).all fun k => localCuts a (k+1)) = true := by decide

def repl : Array Nat := #[12,13,14,0,1,2,3,4,19,6,5,16,8,7,18,9,10,11]
def rimLost (u : Nat) : Bool :=
 let w := (u+1)%15
 !((List.range (repl.size-1)).any fun j =>
   (repl[j]! == u && repl[j+1]! == w) || (repl[j]! == w && repl[j+1]! == u))
theorem replacement_verified :
 repl.toList.Nodup ∧
 ((List.range (repl.size-1)).all (fun j =>
  let a := repl[j]!
  let b := repl[j+1]!
  v a b == 0 && (List.range 3).any (fun i => ro[a]![i]! == b))) = true ∧
 ((List.range 15).all (fun i => repl.toList.contains i)) = true ∧
 ((List.range 15).filter rimLost) = [4,6,8,11] := by decide

#print axioms rotation_verified
#print axioms cut_intervals_verified
#print axioms replacement_verified
end PlanarRimCover