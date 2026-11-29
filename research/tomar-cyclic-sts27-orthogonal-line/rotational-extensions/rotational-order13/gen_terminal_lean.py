"""Ordinary Lean checks for four coverage blockers plus the affine positive control."""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import sys,json
D=Path(sys.argv[1]); E=json.loads(Path(sys.argv[2]).read_text()); AFF=json.loads(Path(sys.argv[3]).read_text())
G=list(range(27)); ALL=(1<<27)-1
T=lambda q:[tuple(map(int,s.split()))for s in (D/q).read_text().splitlines()]
fmt=lambda L:str(L)
print('''import Init.Data.Nat.Bitwise
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace Rotational657

def fill (seen : Nat) (classes : List (List Nat)) : Bool :=
  match classes with
  | [] => true
  | C::Cs => C.any (fun b => (seen &&& b) == 0 && fill (seen ||| b) Cs)
''')
for ix,term in enumerate(r for r in E if r['status']=='BLOCKED'):
 tr=T(term['f']); P=[sum(1<<i for i in t)for t in tr];k=term['block'];m=term['mask']
 assert m==177 and not m>>(k//9)&1
 # Local certificate contains all nine options of every eligible role other than the forced role.
 rows=[P[9*i:9*i+9]for i in range(13)if not(m>>i&1) and i!=k//9]
 assert len(rows)==8
 print(f'-- Normalized system {term["f"]}; omitted mask {m}; forced blocker {tr[k]}.')
 print(f'theorem no_orthogonal_cover_through_{ix} : fill {P[k]} {rows} = false := by decide')
 print(f'#print axioms no_orthogonal_cover_through_{ix}')
e=next(r for r in E if r['status']=='POSITIVE');A=T(e['f']);m=e['mask'];assert m==177
idx=[9*j+i for j in range(13)if m>>j&1 for i in range(9)]
assert len(idx)==36
print('''
abbrev V := Nat × Nat × Nat
def add (u v : V) : V := ((u.1+v.1)%3,(u.2.1+v.2.1)%3,(u.2.2+v.2.2)%3)
def dot (u v : V) : Nat := (u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2)%3
def scale (c : Nat) (u : V) : V := (c*u.1%3,c*u.2.1%3,c*u.2.2%3)
def normalize (u : V) : V := scale (if u.1 != 0 then u.1 else if u.2.1 != 0 then u.2.1 else u.2.2) u
def mem (p : Nat) (t : V) : Bool := p == t.1 || p == t.2.1 || p == t.2.2
''')
print('def triples : Array V := #'+str(A))
print('def coordinates : Array V := #'+str(list(map(tuple,AFF['img']))))
print('def directions : Array V := #'+str(list(map(tuple,AFF['directions']))))
print('def normal : V := '+str(tuple(AFF['normal'])))
print('def normals : List V := '+str(list(map(tuple,AFF['normals']))))
print('def ortho : List (List Nat) := '+str(e['rows']))
print('def omittedBlocks : List Nat := '+str(idx))
print('''
def eligible (b : Nat) := !((177 : Nat).testBit (b/9))
theorem model_is_affine :
    coordinates.size = 27 ∧
    coordinates.toList.eraseDups.length = 27 ∧
    coordinates.toList.all (fun (x,y,z) => x<3 && y<3 && z<3) = true ∧
    triples.toList.all (fun (a,b,c) => add (add coordinates[a]! coordinates[b]!) coordinates[c]! == (0,0,0)) = true := by decide
theorem base_is_affine_direction_resolution :
    (List.range 117).all (fun i =>
      let (a,b,_) := triples[i]!
      normalize (add coordinates[a]! (scale 2 coordinates[b]!)) == directions[i/9]!) = true ∧
    directions.toList.eraseDups.length = 13 := by decide

theorem omitted_is_actual_affine_projective_line :
    (List.range 13).all (fun r => (dot directions[r]! normal == 0) == (177 : Nat).testBit r) = true := by decide

def lm (v : V) := (List.range 13).foldl (fun m j => if dot directions[j]! v == 0 then m ||| 2^j else m) 0
def step (m : Nat) := (m*2)%8192 + m/4096
def trans (m : Nat) : Nat → List Nat | 0 => [] | k+1 => m::trans (step m) k
theorem orbit_is_all_affine_lines :
    (normals.map lm).all (trans 177 13).contains &&
    (trans 177 13).all (normals.map lm).contains = true := by decide

theorem affine_control_admits_orthogonal_line :
    ortho.length = 9 ∧
    ortho.all (fun row => row.length == 9 &&
         (List.range 27).all (fun p => (row.countP (fun b => mem p triples[b]!)) == 1) &&
         (List.range 13).all (fun r => row.countP (fun b => b/9 == r) == if eligible (9*r) then 1 else 0)) = true ∧
    (List.range 117).all (fun b => ortho.flatten.count b == if eligible b then 1 else 0) = true := by decide
def adjacent (a b : Nat) : Bool :=
  a != b && omittedBlocks.any (fun i => mem a triples[i]! && mem b triples[i]!)
def cl (q : Nat) : Nat := dot coordinates[q]! normal
theorem affine_line_graph_is_three_K9 :
    (List.range 27).all (fun x => (List.range 27).all (fun y =>
       adjacent x y == (x != y && cl x == cl y))) = true ∧
    (List.range 3).all (fun t => ((List.range 27).filter (fun x => cl x == t)).length == 9) = true := by decide
#print axioms model_is_affine
#print axioms base_is_affine_direction_resolution
#print axioms affine_control_admits_orthogonal_line
#print axioms affine_line_graph_is_three_K9
end Rotational657
''')
