#!/usr/bin/env python3
from pathlib import Path
from random import Random
from itertools import combinations, permutations, product
import json, sys

c,z,w,a,t=8,9,10,11,12
PP={4,8,16,32,64,128,256,512,1024,2048,4096}
D=Path(__file__).resolve().parent
base=[tuple(map(int,l.split())) for l in (D/'fragment.data').read_text().splitlines()[1:]]

def adj(F):
    A={}
    for i,j,r in F:
        A.setdefault(i,[]).append((j,r))
        A.setdefault(j,[]).append((i,r))
    return A

def has_cycle(F):
    A=adj(F)
    def rec(f,v,s,d):
        for u,l in A[v]:
            if (u==f and s.bit_count()>=3 and d+l in PP
                or u>f and not (s>>u)&1 and rec(f,u,s|(1<<u),d+l)):
                return True
        return False
    return any(rec(v,v,1<<v,0) for v in A)

def paths(A,u,v):
    out=set()
    def rec(x,s,L):
        if x==v: out.add(L);return
        for y,l in A[x]:
            if not s>>y&1:rec(y,s|(1<<y),L+l)
    rec(u,1<<u,0)
    return out

def removed(F,root,remaining):
    out=[];s=[remaining]
    N=max(max(i,j) for i,j,_ in F)+1
    for i,j,w in F:
        if root==j:i,j=j,i
        if i!=root:out.append((i,j,w));continue
        if w==1:s.append(j)
        else:
            s.append(N);out.append((N,j,w-1));N+=1
    assert len(s)==len(set(s))==3
    A=adj(out)
    return [paths(A,i,j) for i,j in combinations(s,2)]

def splice(F):
    R=[e for e in F if c not in e[:2]]
    H=R+[(z,w,1)];J=R+[(a,t,1)]
    spectra=[removed(G,r,s) for G,rs in [(H,(a,t)),(J,(z,w))] for r,s in [rs,rs[::-1]]]
    for i in range(4):
        for j in range(i,4):
            hits=[]
            for x in spectra[i]:
                hits.append([any(p-k-2 in y for p in PP for k in x) for y in spectra[j]])
            if any(not any(hits[k][p[k]] for k in range(3)) for p in permutations(range(3))):
                return None,(i,j,hits)
    return spectra,None

def split(F,k,d,x):
    i,j,l=F.pop(k)
    F.extend([(i,x,d),(x,j,l-d)])

def build():
    F=base[:]
    # In root split branch orient stored c--u, insert immediate neighbor.
    for x,u in [(a,0),(t,1)]:
        k=next(k for k,e in enumerate(F) if e[:2]==(c,u))
        split(F,k,1,x)
    return F
if __name__=="__main__":
    rng=Random(82717043); stats={}
    for trial in range(int(sys.argv[1]) if len(sys.argv)>1 else 100000):
        F=build()
        for r,u in [(a,13),(t,14)]:
            k=rng.choice([k for k,(i,j,l) in enumerate(F) if not any(x>=8 for x in (i,j)) and l>=5])
            i,j,l=F[k];d=rng.randrange(1,l)
            split(F,k,d,u)
            L=rng.randint(3,220)
            if (L^d^1)&1: L+=1
            F.append((r,u,L))
        if has_cycle(F): continue
        H=adj([e for e in F if c not in e[:2]]+[(z,w,1)])
        ok=True
        for p,q in [(a,t),(t,a)]:
            no={i:[(j,l) for j,l in N if j!=p] for i,N in H.items() if i!=p}
            if any(not (PP & {L+ell for ell in paths(no,v,q)}) for v,L in H[p]):
                ok=False
                break
        if not ok: continue
        _,error=splice(F)
        if error:
            k=error[:2];stats[k]=stats.get(k,0)+1
            continue
        (D/'augmented.json').write_text(json.dumps(F)+'\n')
        print(trial,F,stats)
        break
    else:
        print("none",stats)
        sys.exit(1)
