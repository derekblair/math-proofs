#!/usr/bin/env python3
from collections import Counter
from dirty import count_small,closed,L,R,pure,fk
import sys

def points(f):
    rows=[]
    for j in range(64):
        if (f>>j)&1:
            p,v=divmod(j,8);p|=(p.bit_count()&1)<<3;v|=(1^(v.bit_count()&1))<<3
            rows.append(tuple(2*((p>>u)&1)+((v>>u)&1) for u in range(4)))
    return frozenset(rows)

def full(x):return all(any(w[i] for w in x) for i in range(len(next(iter(x)))))

def pointed(F,t):
    A={tuple(x for i,x in enumerate(w) if i!=t) for w in F}
    assert len(A)==len(F)
    return len(A),len({tuple(L[x] for x in w) for w in A}&{tuple(R[x] for x in w) for w in A})

N3={pointed(F,0) for F in count_small(3) if full(F) and not(closed(F)-{0})}
N4=set()
for l in open(sys.argv[1]):
    f=int(l.split()[0],16);p=points(f)
    if full(p) and not(closed(p)-{0}):N4.add(pointed(p,0))
print('three pointed full dirty exclusives',sorted(N3))
print('four pointed full dirty exclusives pairs',len(N4), 'min cardinal',min(n for n,h in N4))
print('overlap-one 3+4 minima',min((2*a*b-x*y,a,x,b,y) for a,x in N3 for b,y in N4))

# Subset / direct control: an actual narrow comb with 3 unclean marks.
def p3(T,n=3):
    if isinstance(T,int):return frozenset({tuple(int(i==T)for i in range(n))})
    return fk(p3(T[0],n),p3(T[1],n))

from itertools import permutations
base=((((2,0),1),((1,0),2)),((3,4),5))
F=p3(base,6);assert len(F)==96 and not pure(F) and closed(F)=={3,4,5}
print('literal dirty-3 narrow comb verified',base)
T=(((2,0),1),((1,0),2))
def rel(t):
    if isinstance(t,int):return t+3
    return tuple(map(rel,t))
W=p3((T,rel(T)),6)
assert len(W)==288 and not closed(W) and not pure(W)
print("sharp disjoint completely dirty 288-load literal fixture", (T,rel(T)))
if len(sys.argv)>2:
    f=sys.argv[2]
    with open(f,'w') as w:
        w.write("import Std\nnamespace PointedData\n")
        w.write("def left : List (Nat × Nat) := "+str(sorted(N3))+"\n")
        w.write("def right : List (Nat × Nat) := "+str(sorted(N4))+"\n")
        w.write("""def width (a b : Nat × Nat) := 2*a.1*b.1-a.2*b.2
theorem pointed_34_lower :
    left.all (fun a => right.all (fun b => decide (384 ≤ width a b))) = true := by decide
theorem pointed_34_attained_in_table :
    left.any (fun a => right.any (fun b => width a b == 384)) = true := by decide
theorem pointed_25_bound (n h : Nat) (hh : h ≤ n) (w : 6*n−2*h ≤ 256) :
    n ≤ 64 := by omega
theorem disjoint_dirty (a b : Nat) (ha : 12 ≤ a) (hb : 12 ≤ b) :
    288 ≤ 2*a*b := by
  calc
    288 = 2*12*12 := by decide
    _ ≤ 2*a*12 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
    _ ≤ 2*a*b := Nat.mul_le_mul_left _ hb
#print axioms pointed_34_lower
#print axioms pointed_34_attained_in_table
#print axioms pointed_25_bound
#print axioms disjoint_dirty
end PointedData
""".replace('−','-'))
