"""Exact isotopy reduction of orbit triples; decompose nonsplit disagreement graphs."""
from collections import Counter,defaultdict
from itertools import product,combinations
from pathlib import Path
import json,sys

def tables(cyc):
    add=lambda x,y: (x+y)%9 if cyc else 3*((x//3+y//3)%3)+(x%3+y%3)%3
    s=[[add(i,j)for j in range(9)]for i in range(9)]
    w=[[s[i].index(j)for i in range(9)]for j in range(9)] # j minus i
    if cyc:
        A=[tuple(k*j%9 for j in range(9))for k in (1,2,4,5,7,8)]
    else:
        A=[]
        for a,b,c,d in product(range(3),repeat=4):
            if (a*d-b*c)%3==0:continue
            A.append(tuple(3*((a*(x//3)+b*(x%3))%3)+(c*(x//3)+d*(x%3))%3 for x in range(9)))
    return s,w,A

def orbit_reduce(cyc,U):
    s,w,A=tables(cyc)
    def can(x):return min(tuple(x[s[u][v]]for v in range(9))for u in range(9))
    while U:
        x=min(U)
        Q=set()
        for M in A:
            I=[M.index(j)for j in range(9)]
            for t in range(9):
                n=tuple(sorted(can(tuple(s[M[g[k]]][t] for k in I))for g in x))
                Q.add(n)
        assert Q<=U
        U-=Q
        yield x,len(Q)

def data_of(G,cyc):
    s,w,A=tables(cyc)
    F=[tuple(s[i][g[w[i][k]]]for i in range(9)) for g in G for k in range(9)]
    assert len(F)==len(set(F))==27
    assert all(set(f)==set(range(9))for f in F)
    assert all(sum(f[i]==g[i]for i in range(9))<=1 for f,g in combinations(F,2))
    Ct=[[tuple(k for k,f in enumerate(F)if f[i]==j)
          for j in range(9)]for i in range(9)]
    Cr=[[Ct[i][j]for i in range(9)]for j in range(9)]
    assert all(len(t)==3 for C in Ct for t in C)
    A=[{u for u,g in enumerate(F)if all(x!=y for x,y in zip(f,g))}for f in F]
    assert all(len(A0)==8 for A0 in A)
    U=set(range(27));C=[]
    while U:
        Q=[min(U)];U.remove(Q[0])
        for a in Q:
            V=U&A[a];U-=V;Q.extend(V)
        C.append(len(Q))
    return F,Ct,Cr,A,sorted(C)

def factors(A):
    V=[(a,b)for a in range(27)for b in sorted(A[a])if b>a]
    X={t:i for i,t in enumerate(V)};assert len(V)==108
    tri=[];bb=[]
    for a,b,c in combinations(range(27),3):
        if b in A[a] and c in A[a] and c in A[b]:
            tri.append((a,b,c));bb.append(sum(1<<X[p]for p in ((a,b),(a,c),(b,c))))
    R=[[]for _ in A]
    for i,T in enumerate(tri):
        for a in T:R[a].append(i)
    masks=[sum(1<<x for x in T)for T in tri]
    def entries(m):
        while m:
            b=m&-m;yield b.bit_length()-1;m^=b
    def search(U,E,L):
        if not U:
            yield E,tuple(L);return
        j=min(([i for i in R[w] if masks[i]&U==masks[i]] for w in entries(U)),key=len)
        for i in j:
            L.append(i)
            yield from search(U^masks[i],E^bb[i],L)
            L.pop()
    S=list(search((1<<27)-1,0,[]))
    return tri,S

def complete(tri,S):
    def bits(m):
        while m:
            v=m&-m;yield v.bit_length()-1;m^=v
    E=[e for e,_ in S]
    A=[0]*108
    for j,e in enumerate(E):
        flag=1<<j
        for u in bits(e):A[u]|=flag
    avoid={}
    def rec(U,F,L):
        if not U:
            assert len(L)==4
            yield [sorted(tri[t]for t in S[j][1])for j in L]
            return
        C=F
        for u in bits(U):
            D=F&A[u]
            if not D:return
            if D.bit_count()<C.bit_count():C=D
        for j in bits(C):
            if j not in avoid:
                n=0
                for u in bits(E[j]):n|=A[u]
                avoid[j]=n
            yield from rec(U^E[j],F&~avoid[j],L+[j])
    yield from rec((1<<108)-1,(1<<len(E))-1,[])

if __name__=='__main__':
    cyc=len(sys.argv)>1 and sys.argv[1]=='cyclic'
    stem='CYCLIC' if cyc else 'F3'
    U={tuple(sorted(tuple(x[9*i:9*i+9])for i in range(3)))for l in Path(stem+'-ORBITS-TRIPLES.txt').read_text().splitlines() if (x:=list(map(int,l.split())))}
    H=Counter();types=Counter()
    for i,(x,m) in enumerate(orbit_reduce(cyc,U),1):
        F,Ct,Cr,A,C=data_of(x,cyc)
        H[tuple(C)]+=m;types[tuple(C)]+=1
        if C==[9,9,9]:continue
        tri,S=factors(A)
        Z=list(complete(tri,S))
        print(stem,i,'raw orbit',m,'components',C,'triangles',len(tri),'factors',len(S),'decomp',len(Z),flush=True)
        if Z:
            Path(f'{stem}-ORBIT-SEED-{i:03}.json').write_text(json.dumps((x,Ct,Cr,Z),separators=(',',':'))+'\n')
    print('TOTAL',stem,i,types,H)
