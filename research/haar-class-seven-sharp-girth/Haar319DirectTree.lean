import Haar319Tree

namespace Haar319Row

structure Row7 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat

def Row7.toArray (r : Row7) : Row := #[r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6]

def directMove (pos : Bool) (c : Nat) (r : Row7) : Row7 :=
  if c = 0 then r else
  let w0 := if c = 1 then 1 else 3
  let w1 := if c = 1 then 1 else 5
  let w2 := if c = 1 then 1 else 11
  let w3 := if c = 1 then 1 else 17
  let w4 := if c = 1 then 1 else 37
  let w5 := if c = 1 then 1 else 67
  let w6 := if c = 1 then 1 else 101
  if pos then
    ⟨((r.v0 + 1 * w0) % modp), ((r.v1 + r.v0 * w1) % modp), ((r.v2 + r.v1 * w2) % modp), ((r.v3 + r.v2 * w3) % modp), ((r.v4 + r.v3 * w4) % modp), ((r.v5 + r.v4 * w5) % modp), ((r.v6 + r.v5 * w6) % modp)⟩
  else
    let z0 := (r.v0 + modp - (1 * w0) % modp) % modp
    let z1 := (r.v1 + modp - (z0 * w1) % modp) % modp
    let z2 := (r.v2 + modp - (z1 * w2) % modp) % modp
    let z3 := (r.v3 + modp - (z2 * w3) % modp) % modp
    let z4 := (r.v4 + modp - (z3 * w4) % modp) % modp
    let z5 := (r.v5 + modp - (z4 * w5) % modp) % modp
    let z6 := (r.v6 + modp - (z5 * w6) % modp) % modp
    ⟨z0, z1, z2, z3, z4, z5, z6⟩

def directKey (r : Row7) : Nat :=
  let a := r.v0
  let a := modp*a+r.v1
  let a := modp*a+r.v2
  let a := modp*a+r.v3
  let a := modp*a+r.v4
  let a := modp*a+r.v5
  let a := modp*a+r.v6
  a

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem directMove_array (pos : Bool) (c : Nat) (r : Row7) :
    (directMove pos c r).toArray = rowMove pos c r.toArray := by
  by_cases h0 : c = 0
  · simp [directMove, rowMove, h0]
  · by_cases h1 : c = 1 <;> cases pos <;>
      simp [directMove,rowMove,h0,h1,Row7.toArray,ws,modp,List.range'_succ,getElem!_def]

theorem directKey_array (r : Row7) : directKey r = key r.toArray := by
  simp [directKey,key,Row7.toArray,Array.foldl]

def directPort (s : Bool × Row7) (c : Nat) : Bool × Row7 :=
  (!s.1, directMove s.1 c s.2)

def directTree (shift whereAt : Nat → Nat) (s : Bool × Row7) (prev index : Nat) : Nat → Bool
  | 0 => owner shift whereAt (directKey s.2) == index
  | k+1 =>
    let c0 := nextPort prev 0
    let c1 := nextPort prev 1
    directTree shift whereAt (directPort s c0) c0 (2*index) k &&
      directTree shift whereAt (directPort s c1) c1 (2*index+1) k

theorem directTree_eq (shift whereAt : Nat → Nat) (s : Bool × Row7) (prev index k : Nat) :
    directTree shift whereAt s prev index k = treeCheck shift whereAt (s.1,s.2.toArray) prev index k := by
  induction k generalizing s prev index with
  | zero => simp [directTree,treeCheck,directKey_array]
  | succ k ih => simp only [directTree,treeCheck,ih,directPort,applyPort,directMove_array]

#print axioms directMove_array
#print axioms directTree_eq
end Haar319Row
