#!/usr/bin/env python3
from pathlib import Path
import json
d=json.loads(Path('CONTROL.json').read_text())
s='''import Std
namespace OddSquareFamilyBitsets
set_option maxRecDepth 45000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 5000000

def allBits (d : Nat) : Nat := 2^(2^d)-1

def stripe (d j : Nat) : Nat := match d, j with
'''
for n in (9,10):
  for j in range(n):
    s+=f"  | {n}, {j} => {sum(1<<i for i in range(1<<n) if not i>>j&1)}\n"
s+='''  | _, _ => 0

def flip (d j z : Nat) : Nat :=
  ((z &&& stripe d j) <<< (2^j)) ||| ((z &&& (allBits d ^^^ stripe d j)) >>> (2^j))

def prefixSigns (d j : Nat) : Nat :=
  (List.range j).foldl (fun v i => v ^^^ (allBits d ^^^ stripe d i)) 0

def negRow (d j z : Nat) : Nat :=
  z ^^^ flip d j z ^^^ prefixSigns d j

def addBit : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x::xs, 0, bit => (x ^^^ bit) :: addBit xs 0 (x &&& bit)
  | x::xs, j+1, bit => x :: addBit xs j bit

def counters (d : Nat) (shifts : List Nat) (z : Nat) : List Nat :=
  (List.range d).foldl (fun acc j => addBit acc shifts[j]! (negRow d j z)) [0,0,0,0,0]

def eqMask (d : Nat) (bits : List Nat) (n : Nat) : Nat :=
  (List.range bits.length).foldl
    (fun v i => v &&& (if n.testBit i then bits[i]! else allBits d ^^^ bits[i]!)) (allBits d)

def card (d row : Nat) : Nat :=
  ((List.range (2^d)).filter fun x => row.testBit x).length

'''
for N in (63,67):
  g=d[str(N)]
  w=g['weights']
  d0=len(w)
  val=[(sum(w)-h)//2 for h in (7,9)]
  z=g['base_plus_mask']
  s+=f'''def m{N} (v : Nat) : Nat :=
  eqMask {d0} (counters {d0} {[(a.bit_length()-1)for a in w]} {z}) v
theorem controls{N} :
    m{N} {val[0]} ||| m{N} {val[1]} = allBits {d0} ∧
    m{N} {val[0]} &&& m{N} {val[1]} = 0 ∧
    card {d0} (m{N} {val[0]}) = {g['base_fields']['7']} ∧
    card {d0} (m{N} {val[1]}) = {g['base_fields']['9']} :=
  ⟨by decide, by decide, by decide, by decide⟩
#print axioms controls{N}

'''
s+='end OddSquareFamilyBitsets\n'
Path('OddSquareFamilyBitsets.lean').write_text(s)
