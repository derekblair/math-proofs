#!/usr/bin/env python3
from pathlib import Path
import json
path=Path('M34-L8-width8-open.ndjson')
obj=json.loads(path.read_text())
assert obj['i']==27880 and obj['m']==126217
assert obj['key']=='(+()+()+()+()+(-(-(+(-(+(-(-(+(-()-()-()-()))))))))))'
code=list(map(int,Path('SK8.txt').read_text().splitlines()[obj['i']].split()))
n=18; T=34; mask=obj['m']
A=[{} for _ in range(n)]
for j,(u,v) in enumerate(zip(code[::2],code[1::2])):
    if not mask>>j&1: u,v=v,u
    A[u][v]=1;A[v][u]=-1
def vertices(u,parent):
    yield u
    for v in A[u]:
        if v!=parent:yield from vertices(v,u)
def cap(u,p):
    V=set(vertices(u,p)); b=len(V)
    leaves=sum(sum(w in V for w in A[v])==1 for v in V)
    C=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31,32]
    if b<=2:return b,b
    if leaves==2:return b,b+int(b in (3,5,7))
    if leaves==3 and b>=5:return b,b+1
    return b,min(C[b],3*(b+leaves)//2-3,
                 22 if b==13 and leaves<=4 else 100,
                 20 if b==12 and leaves<=5 else 100,
                 19 if b==11 and leaves<=6 else 100)
def need(u,s):
    jobs=[]
    for v,t in A[u].items():
        if t==s:
            b,c=cap(v,u); jobs.append((c-b,b))
    mass=answer=0
    for surplus,b in sorted(jobs,reverse=True):
        mass+=b
        answer=max(answer,mass+surplus)
    return answer
excluded=set()
for u in range(n):
    left,right=need(u,-1),need(u,1)
    rng=list(range(left,T-right))
    excluded.update(rng)
    print('pivot',u,'L',left,'R',right,'allowed embedding range',rng)
assert sorted(set(range(T))-excluded)==[15,16,17,18]
assert A[4]=={3:-1,5:-1,6:-1,7:-1,8:-1}
assert A[13]=={12:1,14:1,15:1,16:1,17:1}
R=set(range(n))-{4,5,6,7,8,13,14,15,16,17}
assert len(R)==8 and sum(sum(v in R for v in A[u]) for u in R)==14
assert set(A[4])&R=={3} and set(A[13])&R=={12}
assert list(vertices(3,-1))[0]==3
print('PASS exact last L8 row, min top-host semidegree=15 if all pivot queues fail')
