#!/usr/bin/env python3
"""Render actual raw atlas arcs with independently computed local rows/rank suggestions."""
from collections import Counter
from functools import cache
from itertools import product, combinations
from pathlib import Path
import heapq, json

SRC=Path(__file__).parent
RAW=json.loads((SRC/'charts.json').read_text())
text=(SRC/'published-verify.py').read_text()
a=text.index('def generators('); b=text.index('def check(',a)
ns={'product':product}
exec(text[a:b],ns)
gen=ns['generators']

@cache
def params(kind): return gen(kind)

def traces(data,i,j,origin,start,w):
    # Literal suffix convention: the contribution of a signed mark uses
    # the exponents of the subsequent local steps.
    m,D,V,Z,A,Ai=data[:6]
    def at(M,v): return tuple(sum(a*b for a,b in zip(r,v))%m for r in M)
    def add(u,v,k=1): return tuple((a+k*b)%m for a,b in zip(u,v))
    @cache
    def sigma(q,x):
        if q==0:return Z
        if q>0:return add(x,sigma(q-1,at(A,x)))
        x=at(Ai,x)
        return add(sigma(q+1,x),x,-1)
    s,r=0,origin; seen=[]; local=[]
    for c in [*w,None]:
        x=y=q=0;value=Z
        for row,sgn in reversed(local):
            value=add(value,sigma(q-(sgn<0),(i,j)[row]),sgn)
            q+=sgn
            if row==0:x+=sgn
            else:y+=sgn
        value=add(value,sigma(q,tuple(start)))
        seen.append((s,r,(x,y,*value)))
        if c==1:local.append((r,1-2*s))
        if c==2:assert s==r;r^=1
        s^=1
    assert seen[0][:2]==seen[-1][:2]
    Q=set()
    for a,b in combinations(seen[:-1],2):
        if a[:2]!=b[:2]:continue
        z=tuple(u-v for u,v in zip(a[2],b[2])); assert any(z)
        Q.add(max(z,tuple(-u for u in z)))
    return [row for _,_,row in seen[:-1]],sorted(Q)

def ranks(nodes):
    edges=[[] if n is None else n[3] for n in nodes]
    inc=[0]*len(nodes)
    parents=[None]*len(nodes)
    for p,kids in enumerate(edges):
        for slot,j in enumerate(kids):
            inc[j]+=1
            if parents[j] is None:parents[j]=(p,slot)
    ready=[i for i,k in enumerate(inc) if not k]
    assert ready==[0]
    order=[None]*len(nodes);t=0
    while ready:
        i=heapq.heappop(ready);order[i]=t;t+=1
        for j in edges[i]:
            inc[j]-=1
            if inc[j]==0:heapq.heappush(ready,j)
    assert t==len(nodes)
    return order,parents,edges

def raw(v):
    if isinstance(v,(list,tuple)):return '['+', '.join(map(raw,v))+']'
    return str(v)

def render(name,nodes):
    kind,ic,k=name.split('-')
    data=params(kind)[int(ic)];i,j=data[-1][int(k)]
    result=['#['];counts=Counter(nodes=len(nodes))
    order,parents,edges=ranks(nodes)
    for ix,(rank,pair,kids,n) in enumerate(zip(order,parents,edges,nodes,strict=True)):
        parent='none' if pair is None else 'some '+str(pair)
        packet='none'
        if n is not None:
            origin,start,w,_=n
            rows,keys=traces(data,i,j,origin,start,w)
            assert len(keys)==len(kids)
            counts.update(forks=1,keys=len(keys))
            packet=f'some ⟨{origin}, {raw(start)}, {raw(w)}, {raw(rows)}, {raw(keys)}⟩'
        result.append(f'  ⟨{rank}, {parent}, {raw(kids)}, {packet}⟩'+(',' if ix+1<len(nodes) else ''))
    result+= [']']
    return '\n'.join(result),counts

def main(out):
    out.mkdir(exist_ok=True)
    total=Counter()
    for n,(name,nodes) in enumerate(sorted(RAW.items())):
        dst=out/f'Chart{n:03d}.lean'
        code,c=render(name,nodes);total+=c
        ident=f'data{n:03d}'
        dst.write_text(f"""import Core
namespace NineDag
set_option maxRecDepth 20000
set_option maxHeartbeats 0
-- Raw atlas key: {name}
def {ident} : Dag := {code}
theorem ok{n:03d} : checkDag {ident} = true := by decide
#print axioms ok{n:03d}
end NineDag
""")
    header = ["import Sound"]+[f"import Chart{n:03d}" for n in range(len(RAW))]
    lines = header + ["""namespace NineDag
structure VerifiedChart where
  label : String
  id : Nat × Nat × Nat
  D : Dag
  checked : checkDag D = true
def atlas : List VerifiedChart := ["""]
    for n,name in enumerate(sorted(RAW)):
        kind,c,j=name.split('-')
        tag=int(kind=='C9')
        lines.append(f'  ⟨"{name}", ({tag}, {c}, {j}), data{n:03d}, ok{n:03d}⟩'
                     +(',' if n+1<len(RAW) else ''))
    lines += ["""]
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem atlasLength : atlas.length = 150 := by decide
theorem atlasNodeCount : (atlas.map fun C => C.D.size).sum = 11579 := by decide

def decimalOrder : List Nat :=
  [0,1,10,11,12,13,14,15,16,17,18,19,2,20,3,4,5,6,7,8,9]

def familyIDs (tag j : Nat) : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | c :: cs => ((decimalOrder.filter (fun k => k < c)).map (fun k => (tag,j,k)))
      ++ familyIDs tag (j+1) cs

def expectedIDs : List (Nat × Nat × Nat) :=
  familyIDs 0 0 [21,9,9,9,14,14,4] ++ familyIDs 1 0 [14,14,14,14,14]

theorem decimalOrderCoverage : ∀ k : Fin 21, k.val ∈ decimalOrder := by decide

theorem atlasIDsExact : atlas.map VerifiedChart.id = expectedIDs := by decide

theorem atlasIDsDistinct :
    (atlas.map VerifiedChart.id).eraseDups = atlas.map VerifiedChart.id := by
  rw [atlasIDsExact]
  decide

theorem atlasForkCount :
    (atlas.map fun C => (C.D.toList.filter fun n => n.profile.isSome).length).sum = 647 :=
  by decide +kernel

theorem atlasSlotCount :
    (atlas.map fun C => (C.D.toList.map fun n => n.kids.length).sum).sum = 15106 :=
  by decide +kernel

theorem atlasIDCoverage (r : Nat × Nat × Nat) :
    r ∈ expectedIDs ↔ ∃ C ∈ atlas, C.id = r := by
  rw [← atlasIDsExact]
  exact List.mem_map

theorem actualReach (C : VerifiedChart) (i : Nat) :
    Reach C.D i ↔ i < C.D.size := reach_iff C.checked i

theorem actualBranches (C : VerifiedChart) {i : Nat} {n : Node} (hn : C.D[i]? = some n)
    {P : Profile} (hp : n.profile = some P) (r : Row) :
    r ∈ sameSiteRows P ↔
    ∃ (k j : Nat) (target : Node), P.keys[k]? = some r ∧ n.kids[k]? = some j ∧
      C.D[j]? = some target ∧ n.rank < target.rank := branchSound C.checked hn hp r

#print axioms atlasLength
#print axioms atlasNodeCount
#print axioms atlasIDsExact
#print axioms atlasIDsDistinct
#print axioms atlasIDCoverage
#print axioms atlasForkCount
#print axioms atlasSlotCount
#print axioms actualReach
#print axioms actualBranches
end NineDag"""]
    (out/'Atlas.lean').write_text("\n".join(lines)+"\n")
    assert len(RAW)==150 and total==Counter(nodes=11579,forks=647,keys=15106)
    print('PASS chart renderer',len(RAW),dict(total))
if __name__=='__main__':
    import sys
    main(Path(sys.argv[1]))
