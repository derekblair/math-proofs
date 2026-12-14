import MathProofs.Sheehan.EightCutCensus.Parallel.Data
import Lean.Elab.Term

/-!
# Compact input for the interval checker

The term elaborator only produces a literal table of naturals. It is
outside the proof. Even a completely different table must pass `check`.

The alphabet is A–Z, a–z, 0–9, +, _. Numbers are little-endian in base
64. Each record begins with a one-digit count of free low bits and a tag.
Tag zero needs no further input, tag one gives a two-digit closed vertex
set. Tag k+1 gives six digits of port positions (four bits each) and k
six-digit witnesses. The low twelve bits of a witness give its four
three-bit labels. The remaining bits mark cycle edges starting at vertex
zero, then selected diagonals in lexicographic order.

Bounds occupy two 64-bit fields and the auxiliary data a third. Each
witness needs at most 66 edge bits, 12 label bits and one activity bit.
The 80-bit fields start at bit 192. The examples use at most six.
-/

namespace Sheehan.EightCutCensus.Parallel.Decode

open Lean Elab Term

private def number (bs : ByteArray) (pos size : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [:size] do
    let b := bs[pos+i]!.toNat
    let v := if b ≥ 97 then b - 71 else if b = 95 then 63 else if b ≥ 65 then b - 65
      else if b ≥ 48 then b + 4 else 62
    r := r ||| (v <<< (6*i))
  return r

private def scatter (n len low val : Nat) : Nat := Id.run do
  let mut g := ((val >>> 12) &&& mask n) <<< len
  let mut rest := low
  for j in [:n-4] do
    let b := 1 <<< rest.log2
    if val.testBit (12+n+j) then g := g ||| b
    rest := rest ^^^ b
  return g ||| (((val &&& 4095) + 4096) <<< (len+n))

/-- Generate rows in a 1024-bit scratch layout, before transposition. -/
private def unpack (n start : Nat) (s : String) : Array Nat × Nat := Id.run do
  let bs := s.toUTF8
  let len := n*(n-3)/2
  let mut low := start
  let mut pos := 0
  let mut rows := #[]
  let mut count := 0
  for _ in [:bs.size] do
    if pos ≥ bs.size then break
    let free := number bs pos 1
    let tag := number bs (pos+1) 1
    pos := pos+2
    let high := low + mask free
    let mut x := low ||| (high <<< 64)
    if tag == 1 then
      x := x ||| (number bs pos 2 <<< 128)
      pos := pos+2
    else if tag > 1 then
      count := max count (tag-1)
      x := x ||| (number bs pos 6 <<< (128+n))
      pos := pos+6
      for j in [:tag-1] do
        let g := scatter n len low (number bs pos 6)
        x := x ||| (g <<< (192+80*j))
        pos := pos+6
    rows := rows.push x
    low := high + 1
  return (rows,count)

/-- Exchange the row and field indices by swapping one bit at a time. -/
private def transpose (rows : Array Nat) : Array Nat := Id.run do
  let mut t := rows
  for _ in [:((1024-rows.size%1024)%1024)] do t := t.push 0
  for b in [:10] do
    let step := 1 <<< b
    let stripe := mask 1024 / (1 + (1 <<< step))
    for jj in [:t.size/(2*step)] do
      let block := jj*2*step
      for j in [block:block+step] do
        let x := t[j]!
        let y := t[j+step]!
        let swap := ((x >>> step) ^^^ y) &&& stripe
        t := t.set! j (x ^^^ (swap <<< step))
        t := t.set! (j+step) (y ^^^ swap)
  let mut stride := 1024
  for _ in [:rows.size.log2] do
    if stride ≥ t.size then break
    for jj in [:(t.size+2*stride-1)/(2*stride)] do
      let block := jj*2*stride
      if block+stride ≥ t.size then break
      for j in [block:block+1024] do
        t := t.set! j (t[j]! ||| (t[j+stride]! <<< stride))
    stride := 2*stride
  return t

private def table (n start : Nat) (s : String) : Table := Id.run do
  let (rs,count) := unpack n start s
  let t := transpose rs
  let ks := keys n
  let pos := (edges n).map fun e =>
    if rim n e.1 e.2 then ks.length + (if e.2 = e.1+1 then e.1 else n-1) else ks.idxOf e
  let bound := fun b => pos.map fun j => if j < ks.length then t[b+j]! else 0
  let aux := (List.range (n+32)).map fun j => t[128+j]!
  let graphs := (List.range count).map fun k =>
    let offset := 192+80*k
    (pos.map fun j => t[offset+j]!) ++ ((List.range 13).map fun j => t[offset+ks.length+n+j]!)
  return bound 0 :: bound 64 :: aux :: graphs

elab "columns% " n:num start:num s:str : term => do
  let m := n.getNat
  unless 10 ≤ m && m ≤ 12 do throwError "Unsupported polygon"
  let t := table m start.getNat s.getString
  let rows ← t.mapM fun l => Meta.mkListLit (mkConst ``Nat) (l.map mkRawNatLit)
  Meta.mkListLit (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) rows

end Sheehan.EightCutCensus.Parallel.Decode
