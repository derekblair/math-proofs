from itertools import permutations,product
from pathlib import Path
from collections import Counter

names=['elem','cyclic1','cyclic4','cyclic7']
OF={}; patterns=set()
PP=list(permutations(range(3)))
def canon(row):
 un=[tuple(row[i:i+3])for i in range(0,27,3)]; om=row[-3:]
 choices=[[(p[:j]+(3,)+p[j:])for p in PP]for j in om]
 return min(tuple(sorted(tuple(r[j]for j in p)for r in L))
    for L in [tuple((A[a],B[b],C[c])for a,b,c in un)for A,B,C in product(*choices)]for p in PP)
for k,name in enumerate(names):
 F=Path(name+'.run').read_text().splitlines()
 G=[tuple(map(int,s.split()[1:]))for s in F if s.startswith('FIBRE-OMITS ')]
 X=[tuple(map(int,s.split()[1:]))for s in F if s.startswith('NOALIGN ')]
 comp=[p.split()for p in F if p.startswith('case ')]
 # Charts column counts non-split, split is handled separately.
 assert all(L[9]=='0' and L[-2:]==['capped','0'] for L in comp),name
 if k==0:
  assert len(comp)==2 and len(G)==30 and len(X)==198 and len(set(X))==72
  assert {int(L[1]):(int(L[7]),int(L[11]))for L in comp}=={7:(64830,64830),11:(198,0)}
  assert {q[0]&511 for q in G}=={7}
  want=(7,56,448)*3
 else:
  assert len(comp)==84 and len(G)==90 and len(X)==324 and len(set(X))==138
  assert {int(L[1]):int(L[11])for L in comp if int(L[11])}=={73:288,146:288,292:288}
  assert {q[0]&511 for q in G}=={73,146,292}
  assert sum(int(L[7])for L in comp)==1188
  want=(73,146,292)*3
 assert all(len(q)==11 and q[1]==9 and q[2:]==want for q in G)
 OF[name]=sorted({q[2:]for q in G})
 H={canon(r)for r in set(X)}
 assert len(H)==(3 if k==0 else 1)
 patterns.update(H)
 # Double-check the exact alternative reference produced the same terminal multiset.
 other=Path(name+'.control').read_text().splitlines()
 assert Counter((s for s in F if s.startswith(('FIBRE-OMITS ','NOALIGN '))))==Counter((s for s in other if s.startswith(('FIBRE-OMITS ','NOALIGN '))))
 assert Counter(' '.join(w for i,w in enumerate(L.split())if i!=5)for L in F if L.startswith('case '))==Counter(' '.join(w for i,w in enumerate(L.split())if i!=5)for L in other if L.startswith('case '))
 print(f'{name}: {len(G)} accepted profiles, {len(X)} failed alignment tables, {len(H)} canonical patterns',file=__import__('sys').stderr)
assert len(patterns)==4
for C in patterns:
 assert not any(all(len({x,p[y],q[z]})==3 for x,y,z in C)for p,q in product(PP,repeat=2))

print('''import Init.Data.Nat.Bitwise
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace GroupTripled
abbrev C := Nat × Nat × Nat
def perms : List (List Nat) := '''+str(list(map(list,PP)))+'''
def coloursDistinct (rows : List C) : Bool :=
  perms.any fun a => perms.any fun b =>
    rows.all (fun (u,v,w) => u != a[v]! && u != b[w]! && a[v]! != b[w]!)
''')
for i,v in enumerate(sorted(patterns)):
 print(f'theorem colour_impossible_{i} : coloursDistinct {list(v)} = false := by decide')
for name in names:
 print(f'def accepted_{name} : List (List Nat) := '+str([list(q)for q in OF[name]]))
 want=[7,56,448]*3 if name=='elem' else [73,146,292]*3
 print(f'theorem coset_factor_{name} : accepted_{name} = [{want}] := by decide')
for tag,kind in [('elem','scalar.TD'),('cyclic','cyclic_1.TD')]:
 lines=list(tuple(map(int,r.split()))for r in Path(kind).read_text().splitlines())
 take=[i for i in range(9)if (i<3 if tag=='elem' else i%3==0)]
 adj=[(x,y+9,z+18)for i,(x,y,z) in enumerate(lines)if i//9 in take]
 adj+= [(9*f+a,9*f+b,9*f+c)for f in range(3)for a,b,c in ([(0,1,2),(3,4,5),(6,7,8)] if tag=='elem' else [(0,3,6),(1,4,7),(2,5,8)])]
 print(f'def edges_{tag} : List C := '+str(adj))
print('''
def mem (n : Nat) : C → Bool | (a,b,c) => n == a || n == b || n == c
def adjacent (es : List C) (a b : Nat) := a != b && es.any (fun t => mem a t && mem b t)
def elemQuot (a : Nat) := a%9/3
def zyQuot (a : Nat) := a%3
def label (q : Nat → Nat) (a : Nat) := if a<18 then q a else (2*q a)%3
def certifiesSplit (es : List C) (q : Nat → Nat) : Bool :=
  (List.range 27).all (fun x => (List.range 27).all (fun y =>
    adjacent es x y == (x != y && label q x == label q y))) &&
  ([0,1,2] : List Nat).all (fun t => ((List.range 27).filter (fun x => label q x == t)).length == 9)
theorem elementary_three_cliques : certifiesSplit edges_elem elemQuot = true := by decide
theorem cyclic_three_cliques : certifiesSplit edges_cyclic zyQuot = true := by decide
#print axioms colour_impossible_0
#print axioms colour_impossible_3
#print axioms elementary_three_cliques
#print axioms cyclic_three_cliques
end GroupTripled
''')
