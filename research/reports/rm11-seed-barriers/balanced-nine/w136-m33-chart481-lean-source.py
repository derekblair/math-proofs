from pathlib import Path
import json
src=json.loads(Path('lean-fixtures.json').read_text())
def l(x):return '['+', '.join(map(str,x))+']'
s=r'''import Lean
namespace Chart481FullEven
def I : List Nat := List.range 64
def degree (m : Nat) : Nat := (List.range 6).countP (fun b => m.testBit b)
def on (m x : Nat) : Bool := (m &&& x) == m
def menu (j : Nat) : List Nat :=
  match j with
  | 0 => [0]
  | 1 => [1]
  | 2 => [0,2]
  | 3 => [1,3]
  | 4 => [0,2]
  | 5 => [1]
  | 6 => [0]
  | _ => []
def square (n : Nat) : Nat := n*n
abbrev Bound := List Nat × Nat × Nat
def bounded (xs : List Nat) : List Bound :=
  xs.foldr (fun j acc =>
    let m := menu j
    let lo := square m.head! + (acc.head?.map (fun x => x.2.1)).getD 0
    let hi := square m.getLast! + (acc.head?.map (fun x => x.2.2)).getD 0
    (m,lo,hi)::acc) []
def magnitudes : List Bound → Nat → List (List Nat)
  | [], z => if z == 0 then [[]] else []
  | (m,lo,hi) :: rest, z =>
    if z < lo || hi < z then [] else
      m.flatMap fun a => if a*a ≤ z then (magnitudes rest (z-a*a)).map (List.cons a) else []
def witnessOK (row : List Nat) : Bool :=
  (row.all (fun y => y<128)) &&
  (I.all fun m => if degree m > 2 then true
                  else (row.countP fun y => on m y) % 2 == 0) &&
  (row.countP fun y => y.testBit 6) % 2 == 1
def bank : Array (List Nat) := #[
'''
s+=',\n'.join('  '+l(x) for x in src['witnesses'])+'\n]\n'
s+=r'''
structure Input where
  odd : List Nat
  mean : List Nat
  q : Nat
  cert : List Nat

def lowerBits (means : Array Nat) : Array Nat :=
  (I.map fun m =>
    (I.countP fun x => on x m && (menu (means[x]!)).head! % 2 == 1) % 2).toArray

def residueOffset (odd : List Nat) (low : Array Nat) : Array Nat :=
  (I.map fun y =>
    let lower := ((I.filter fun x => on x y).map fun m => low[m]!).sum
    let cubic := ((I.filter fun m => degree m == 3 && on m y).map
                    fun m => odd.countP fun x => on m x).sum
    (lower/2 + cubic) % 2).toArray

def certify (x : Input) : Bool :=
  x.mean.length == 64 && x.mean.all (fun a => a ≤ 6) &&
  x.odd.all (fun t => t < 64) && ((x.odd.eraseDups).length == x.odd.length) &&
  let low := lowerBits x.mean.toArray
  (I.all fun m => if degree m > 2 then low[m]! == 0 else true) &&
  let offset := residueOffset x.odd low
  let mag := magnitudes (bounded x.mean) (4 * (x.odd.length+4*x.q))
  (mag.length == x.cert.length) &&
  ((mag.zip x.cert).all fun (d, idx) =>
     idx < bank.size &&
     let w := bank[idx]!
     let a := d.toArray
     w.all fun y =>
       let k := y &&& 63
       let m := a[k]!
       m%2==0 && (((m/2 + offset[k]!)%2 == 1) == y.testBit 6))

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
theorem checkedBank : bank.size = 142 ∧ (bank.toList.all witnessOK) = true := by
  decide
'''
for i,x in enumerate(src['fixtures']):
 s+=f'def input{i:02} : Input := ⟨{l(x["fixed"])}, {l(x["meanIndex"])}, {x["q"]}, {l(x["witnessIndex"])}⟩\n'
 s+=f'theorem case{i:02} : certify input{i:02} = true := by\n  decide\n'
s+='\n#print axioms checkedBank\n'
for i in range(32): s+=f'#print axioms case{i:02}\n'
s+='end Chart481FullEven\n'
Path('Chart481FullEven.lean').write_text(s)
