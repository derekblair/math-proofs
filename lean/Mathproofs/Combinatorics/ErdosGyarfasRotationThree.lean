import Mathlib

/-! Finite kernel certificates for the cyclic-three-action regular cover packet.
The lifting theorem and the group reduction are separate from this file. -/
namespace Mathproofs.ErdosGyarfasRotationThree

set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev Mark := Nat × Int × Int × Int
abbrev Edge := Nat × Nat × Int
abbrev Ledger := Int × Int × Int × Int × Int × Int
structure Chart where
  shape : Nat
  angle : Int
  swap : Bool
  exactCounts : Bool
  word : List Nat

def edges (s : Nat) : List Edge :=
  match s with
  | 0 => [(0, 1, 0), (0, 2, 0), (2, 1, 1), (0, 3, 0), (3, 1, 2)]
  | 1 => [(0, 1, 0), (1, 2, 0), (0, 3, 0), (1, 4, 0), (2, 5, 0), (3, 4, 1), (4, 5, 2)]
  | 2 => [(0, 1, 0), (1, 2, 0), (2, 3, 0), (0, 3, 1), (4, 5, 0), (5, 6, 0), (6, 7, 0), (4, 7, 2), (0, 4, 0)]
  | 3 => [(0, 1, 0), (1, 2, 0), (2, 3, 0), (0, 3, 1), (4, 5, 0), (5, 6, 0), (6, 7, 0), (4, 7, 2), (0, 8, 0), (4, 8, 0)]
  | _ => []

def label (u v : Nat) : List Edge → Option Int
  | [] => none
  | (a,b,g) :: rest =>
      if u = a ∧ v = b then some g
      else if u = b ∧ v = a then some (-g)
      else label u v rest

def rotate (x y j : Int) : Int × Int :=
  if j % 3 = 0 then (x,y) else if j % 3 = 1 then (-y,x-y) else (y-x,-x)

def gain (c : Chart) (g : Int) : Int × Int × Int :=
  if g = 0 then (0,0,0) else
  let rawOne := g.natAbs == 1
  let (x,y,j) := if rawOne != c.swap then (0,0,1) else (1,0,c.angle)
  if g < 0 then
    let (a,b) := rotate (-x) (-y) (-j)
    (a,b,(-j) % 3)
  else (x,y,j)

def advance (m : Mark) (v : Nat) (q : Int × Int × Int) : Mark :=
  let (_,x,y,j) := m
  let (a,b,t) := q
  let (xx,yy) := rotate x y t
  (v,a+xx,b+yy,(t+j) % 3)

def trace (c : Chart) (m : Mark) : List Nat → Option (List Mark × Mark)
  | [] => some ([],m)
  | v :: rest => do
      let g ← label m.1 v (edges c.shape)
      let (T,last) ← trace c (advance m v (gain c (-g))) rest
      pure (m :: T, last)

def bump (L : Ledger) (k : Nat) (j s : Int) : Ledger :=
  let (a,b,c,d,e,f) := L
  if k = 1 then
    if j = 0 then (a+s,b,c,d,e,f) else if j = 1 then (a,b+s,c,d,e,f) else (a,b,c+s,d,e,f)
  else
    if j = 0 then (a,b,c,d+s,e,f) else if j = 1 then (a,b,c,d,e+s,f) else (a,b,c,d,e,f+s)

def collect (c : Chart) (j : Int) (L : Ledger) (u : Nat) :
    List Nat → Option (Int × Ledger)
  | [] => some (j,L)
  | v :: us => do
      let g ← label u v (edges c.shape)
      if g = 0 then collect c j L v us else
        let k := g.natAbs
        let t := if (k == 1) != c.swap then 1 else c.angle
        if g > 0 then collect c ((j+t)%3) (bump L k j 1) v us
        else
          let z := (j-t)%3
          collect c z (bump L k z (-1)) v us

def goodLedger (c : Chart) (j : Int) (L : Ledger) : Bool :=
  let (a,b,d,e,f,g) := L
  (j == 0) && (a == b) && (a == d) && (e == f) && (e == g) &&
    (!c.exactCounts || ((a == 0) && (e == 0)))

def diff (P Q : Mark) : Bool :=
  let (u,x,y,r) := P
  let (v,a,b,s) := Q
  if u = v ∧ r = s then
    let i := x-a
    let j := y-b
    let n := i*i-i*j+j*j
    [1,2,3,4,6,8,9].contains n
  else true

def separated : List Mark → Bool
  | [] => true
  | P :: rest => rest.all (diff P) && separated rest

def check (c : Chart) : Bool :=
  match c.word with
  | [] => false
  | r :: rest =>
      let W := rest ++ [r]
      match trace c (r,0,0,0) W, collect c 0 (0,0,0,0,0,0) r W with
      | some (P,last), some (j,L) =>
          ([16,32,64].contains c.word.length) && (last == (r,0,0,0)) &&
            separated P && goodLedger c j L
      | _, _ => false

def word0 : Chart := ⟨1, 0, false, false, [0, 1, 2, 5, 4, 1, 0, 3, 4, 1, 2, 5, 4, 1, 0, 3, 4, 1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 4, 3]⟩
theorem checked0 : check word0 = true := by decide

def word1 : Chart := ⟨1, 0, true, false, [0, 1, 2, 5, 4, 1, 0, 3, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 4, 5, 2, 1, 4, 3, 0, 1, 4, 5, 2, 1, 4, 3]⟩
theorem checked1 : check word1 = true := by decide

def word2 : Chart := ⟨1, 1, false, false, [0, 1, 2, 5, 4, 1, 0, 3, 4, 1, 0, 3, 4, 5, 2, 1, 4, 5, 2, 1, 0, 3, 4, 1, 0, 3, 4, 1, 2, 5, 4, 3]⟩
theorem checked2 : check word2 = true := by decide

def word3 : Chart := ⟨1, 1, true, false, [0, 1, 2, 5, 4, 1, 0, 3, 4, 1, 0, 3, 4, 5, 2, 1, 4, 5, 2, 1, 0, 3, 4, 1, 0, 3, 4, 1, 2, 5, 4, 3]⟩
theorem checked3 : check word3 = true := by decide

def word4 : Chart := ⟨1, 2, false, false, [0, 1, 2, 5, 4, 1, 0, 3, 4, 5, 2, 1, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 4, 5, 2, 1, 4, 3, 0, 1, 4, 3]⟩
theorem checked4 : check word4 = true := by decide

def word5 : Chart := ⟨1, 2, true, false, [0, 1, 2, 5, 4, 1, 0, 3, 4, 5, 2, 1, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 4, 5, 2, 1, 4, 3, 0, 1, 4, 3]⟩
theorem checked5 : check word5 = true := by decide

def word6 : Chart := ⟨2, 0, false, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4]⟩
theorem checked6 : check word6 = true := by decide

def word7 : Chart := ⟨2, 0, true, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 1, 2, 3, 0, 4, 7, 6, 5, 4, 7, 6, 5, 4, 0, 1, 2, 3, 0, 4, 7, 6, 5, 4, 7, 6, 5, 4]⟩
theorem checked7 : check word7 = true := by decide

def word8 : Chart := ⟨2, 1, false, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4]⟩
theorem checked8 : check word8 = true := by decide

def word9 : Chart := ⟨2, 1, true, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4]⟩
theorem checked9 : check word9 = true := by decide

def word10 : Chart := ⟨2, 2, false, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4]⟩
theorem checked10 : check word10 = true := by decide

def word11 : Chart := ⟨2, 2, true, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4, 0, 3, 2, 1, 0, 4, 5, 6, 7, 4, 0, 1, 2, 3, 0, 4, 5, 6, 7, 4]⟩
theorem checked11 : check word11 = true := by decide

def word12 : Chart := ⟨3, 0, false, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7, 4, 8, 0, 3, 2, 1, 0, 8, 4, 5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7, 4, 8, 0, 3, 2, 1, 0, 8, 4, 5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7, 4, 8]⟩
theorem checked12 : check word12 = true := by decide

def word13 : Chart := ⟨3, 0, true, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 5, 6, 7, 4, 8, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 8, 4, 7, 6, 5, 4, 8, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 8, 4, 7, 6, 5, 4, 8]⟩
theorem checked13 : check word13 = true := by decide

def word14 : Chart := ⟨3, 1, false, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 1, 2, 3, 0, 8, 4, 7, 6, 5, 4, 8, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8]⟩
theorem checked14 : check word14 = true := by decide

def word15 : Chart := ⟨3, 1, true, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 1, 2, 3, 0, 8, 4, 7, 6, 5, 4, 8, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8]⟩
theorem checked15 : check word15 = true := by decide

def word16 : Chart := ⟨3, 2, false, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 3, 2, 1, 0, 8, 4, 5, 6, 7, 4, 8, 0, 3, 2, 1, 0, 8, 4, 7, 6, 5, 4, 8, 0, 3, 2, 1, 0, 8, 4, 5, 6, 7, 4, 8]⟩
theorem checked16 : check word16 = true := by decide

def word17 : Chart := ⟨3, 2, true, false, [0, 1, 2, 3, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 1, 2, 3, 0, 8, 4, 5, 6, 7, 4, 8, 0, 3, 2, 1, 0, 8, 4, 5, 6, 7, 4, 8, 0, 3, 2, 1, 0, 8, 4, 7, 6, 5, 4, 8, 0, 3, 2, 1, 0, 8, 4, 5, 6, 7, 4, 8]⟩
theorem checked17 : check word17 = true := by decide

def word18 : Chart := ⟨0, 0, false, false, [0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 3, 0, 1, 2, 0, 1, 3, 0, 2, 1, 0, 2, 1, 3, 0, 1, 3, 0, 2, 1, 3]⟩
theorem checked18 : check word18 = true := by decide

def word19 : Chart := ⟨0, 0, true, false, [0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 3, 1, 2, 0, 3, 1, 0, 3, 1, 2, 0, 1, 3]⟩
theorem checked19 : check word19 = true := by decide

def word20 : Chart := ⟨0, 1, false, false, [0, 1, 2, 0, 1, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 2]⟩
theorem checked20 : check word20 = true := by decide

def word21 : Chart := ⟨0, 1, true, false, [0, 1, 2, 0, 1, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 2]⟩
theorem checked21 : check word21 = true := by decide

def word22 : Chart := ⟨0, 2, false, false, [0, 1, 2, 0, 1, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 2]⟩
theorem checked22 : check word22 = true := by decide

def word23 : Chart := ⟨0, 2, true, false, [0, 1, 2, 0, 1, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 2]⟩
theorem checked23 : check word23 = true := by decide

def word24 : Chart := ⟨0, 0, false, true, [0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 2, 1, 0, 2, 1, 0, 3, 1, 2, 0, 1, 2, 0, 3, 1, 0, 2, 1, 0, 2, 1, 3]⟩
theorem checked24 : check word24 = true := by decide

def word25 : Chart := ⟨0, 0, true, true, [0, 1, 2, 0, 3, 1, 0, 2, 1, 3, 0, 2, 1, 0, 2, 1, 3, 0, 2, 1, 3, 0, 1, 2, 0, 3, 1, 2, 0, 3, 1, 2]⟩
theorem checked25 : check word25 = true := by decide

def word26 : Chart := ⟨0, 1, false, true, [0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 3, 0, 2, 1, 0, 3, 1, 2, 0, 3, 1, 0, 2, 1, 0, 3, 1, 0, 2, 1, 3]⟩
theorem checked26 : check word26 = true := by decide

def word27 : Chart := ⟨0, 1, true, true, [0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 3, 0, 2, 1, 0, 3, 1, 2, 0, 3, 1, 0, 2, 1, 0, 3, 1, 0, 2, 1, 3]⟩
theorem checked27 : check word27 = true := by decide

def word28 : Chart := ⟨0, 2, false, true, [0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 3, 1, 0, 3, 1, 0, 2, 1, 3, 0, 2, 1, 0, 3, 1, 0, 2, 1, 3]⟩
theorem checked28 : check word28 = true := by decide

def word29 : Chart := ⟨0, 2, true, true, [0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 3, 1, 0, 3, 1, 0, 2, 1, 3, 0, 2, 1, 0, 3, 1, 0, 2, 1, 3]⟩
theorem checked29 : check word29 = true := by decide


def charts : List Chart := [word0, word1, word2, word3, word4, word5, word6, word7, word8, word9, word10, word11, word12, word13, word14, word15, word16, word17, word18, word19, word20, word21, word22, word23, word24, word25, word26, word27, word28, word29]
theorem chartCount : charts.length = 30 := rfl
theorem all_chart_checks : charts.all check = true := by
  simp [charts, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29]

#print axioms all_chart_checks
end Mathproofs.ErdosGyarfasRotationThree
