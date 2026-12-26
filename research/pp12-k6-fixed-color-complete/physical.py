from skeleton import *
import sys,contextlib
def mask(E0):return sum(1<<I[e]for e in E0)
STAR=[I[0,i]for i in V[1:]]
cuts=[mask(e for e in E if i in e)for i in V[1:]]
D=[z for z in range(32768)if all(not(z>>k&1)for k in STAR)]
def gauge(z):
 for k,t in zip(STAR,cuts):
    if z>>k&1:z^=t
 return z
def build(S,z):
 R=[];visited=set()
 for i in S:
    L,F=M[i];Q=[(2*u,2*u+1)for u in L]
    for u,v in F:
       b=(z>>I[u,v]&1)^((u,v)in visited)
       visited.add((u,v))
       Q.extend(((2*u,2*v+b),(2*u+1,2*v+(1^b))))
    R.append(tuple(Q))
 return R
def transform(F,p):
 q=[2*p[i//2]+i%2 for i in range(12)]
 return [tuple(sorted(tuple(sorted((q[u],q[v])))for u,v in C))for C in F]
def extract(F,S,ds):
 own=collections.defaultdict(list)
 for C in F:
    L=tuple(sorted(u//2 for u,v in C if u//2==v//2))
    T=tuple(sorted({(u//2,v//2)for u,v in C if u//2!=v//2}))
    s=0
    for u,v in C:
       if u//2!=v//2:s|=((u^v)&1)<<I[u//2,v//2]
    own[ID[L,T]].append(s)
 assert tuple(sorted(i for i,U in own.items()for _ in U))==S
 z=0;seen=set()
 for i in sorted(own):
    if len(own[i])==2:assert own[i][0]^own[i][1]==mask(M[i][1])
    for e in M[i][1]:
       if e not in seen:z|=own[i][0]&(1<<I[e]);seen.add(e)
 assert len(seen)==15
 return min(gauge(z^r)for r in ds)
def main(path):
 L=[[]for _ in range(26)]
 for line in open(path):
    k,*r=map(int,line.split())
    F=[tuple(zip(r[i:i+12:2],r[i+1:i+12:2]))for i in range(0,132,12)]
    assert sorted(e for T in F for e in T)==list(combinations(range(12),2))
    L[k].append(F)
 for k,(tag,S,orb) in enumerate(types(alt=True)):
    H=[p for p,t in zip(ALL,P)if tuple(sorted(t[i]for i in S))==S]
    assert len(H)*orb==720
    G=[mask(M[i][1])for i in set(S)if S.count(i)==2]
    R={sum(z for z,t in zip(G,b)if t)for b in product((0,1),repeat=len(G))}
    assert len(R)==1<<len(G)
    assert {z^gauge(z)for z in range(32768)}&R=={0}
    Q={extract(build(S,z),S,R)for z in D}
    assert len(Q)==1<<(10-len(G))
    C=collections.Counter();free={}
    while Q:
       z=min(Q);F=build(S,z)
       O={extract(transform(F,p),S,R)for p in H}
       assert O<=Q and z in O and len(H)%len(O)==0
       Q-=O;C[len(H)//len(O)]+=1
       if len(O)==len(H):
          for u in O:free[u]=z
    r=[free[extract(F,S,R)]for F in L[k]]
    assert len(r)==len(set(r)) and set(r)==set(free.values())
    print(k,tag,orb,len(G),5+len(G),len(H),False,dict(sorted(C.items())))
 print('free',sum(map(len,L)))
if __name__=='__main__':main(sys.argv[1])
