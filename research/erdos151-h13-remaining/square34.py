#!/usr/bin/env python3
"""Conservative finite rooted certificate, not a global graph census."""
from itertools import combinations, permutations
from functools import cache
W=tuple(sum(1<<j for j in range(8) if (i-j)%8 in (1,4,7)) for i in range(8))
SQ=51  # 0,1,4,5 as a MASK only; no cyclic-order assumptions.
S={i for i in range(8) if SQ>>i&1}
wpairs=tuple(combinations(range(8),2))
wedges=tuple((i,j)for i,j in wpairs if W[i]>>j&1)
assert {frozenset((i+j)%8 for i in S) for j in range(8)} == {frozenset(c) for c in combinations(range(8),4) if all(sum(W[i]>>j&1 for j in c)==2 for i in c)}
part=lambda m:set(j for j in range(8) if m>>j&1)

# Any vertex at distance two from p adjacent to x in W=N_F(p)
# is a nonneighbor of p in N_F(x). Its witness W[x]&mask identifies
# it within that link once the neighbors of p have been labeled.
adjtable={}
out=set(range(8))-part(W[0])-{0}
for x in range(8):
    for labels in permutations(part(W[x])):
        enc=lambda y:sum(1<<u for u,v in zip(labels,sorted(part(W[0]))) if W[y]>>v&1)
        ws={y:enc(y) for y in out}
        assert len(set(ws.values()))==4
        assert sorted(b.bit_count() for b in ws.values())==[1,1,2,2]
        for y,z in permutations(out,2):
            a,b=ws[y],ws[z]
            adjtable.setdefault((x,a,b),set()).add(bool(W[y]>>z&1))

def relation(x,a,b):
    r=adjtable.get((x,W[x]&a,W[x]&b),set())
    if len(r)==1: return next(iter(r))
    if len(r)==2: return None
    return 'impossible'

types=[b for b in range(1,256)
       if all((W[i]&b).bit_count() in (1,2) for i in part(b))]
def feats(b):
    return frozenset([2*i+(W[i]&b).bit_count()-1 for i in part(b)]
      +[16+k for k,(i,j) in enumerate(wedges) if {i,j}<=part(b)])
Fs={b:feats(b) for b in types}
def compatible(a,b):
    if a==b: return False
    statuses={relation(i,a,b) for i in part(a&b)}-{None}
    return 'impossible' not in statuses and len(statuses)<=1
com={b:frozenset(c for c in types if compatible(b,c)) for b in types}
by={f:frozenset(b for b in types if f in Fs[b]) for f in range(28)}

@cache
def covers(ch,rem):
    if not any(rem): return frozenset([ch])
    eligible=set(types)-set(ch)
    for t in ch: eligible.intersection_update(com[t])
    for f in range(28):
        if not rem[f]: eligible.difference_update(by[f])
    best=min((f for f in range(28) if rem[f]),key=lambda f:len(eligible&by[f]))
    if len(eligible&by[best])<rem[best]: return frozenset()
    out=set()
    for b in sorted(eligible&by[best]):
        out.update(covers(tuple(sorted(ch+(b,))),tuple(r-int(f in Fs[b]) for f,r in enumerate(rem))))
    return frozenset(out)

def start(A):
    n=9+len(A)
    E=[set() for _ in range(n)]
    N=[set() for _ in range(n)]
    def put(X,i,j): X[i].add(j); X[j].add(i)
    for i in range(8):
        put(E,i,8)
        for j in range(i):
            put(E if W[i]>>j&1 else N,i,j)
    for k,b in enumerate(A,9):
        put(N,k,8)
        for i in range(8): put(E if b>>i&1 else N,k,i)
    for j,k in combinations(range(9,n),2):
        a,b=A[j-9],A[k-9]
        rs={relation(x,a,b) for x in part(a&b)}-{None}
        assert 'impossible' not in rs and len(rs)<=1
        if rs: put(E if rs.pop() else N,j,k)
    D=S|{8}|{k for k in range(9,n) if A[k-9]&SQ}
    return E,N,D

def targets(E,N,D):
    for i in range(len(E)):
        if i in D or len(E[i]&D)<5: continue
        if not all(s in E[i] or (s in N[i] and E[i]&E[s]) for s in S): continue
        yield i

WP=set(sum(int(bool(W[P[i]]>>P[j]&1))<<k for k,(i,j) in enumerate(wpairs))
       for P in permutations(range(8)))
assert len(WP)==2520
def propagate(E,N):
    while True:
        add=0
        for v in range(len(E)):
            if len(E[v])>8: return False
            if len(E[v])<8: continue
            neigh=sorted(E[v]); knownon=knownoff=0
            for k,(i,j) in enumerate(wpairs):
                if neigh[j] in E[neigh[i]]:knownon|=1<<k
                if neigh[j] in N[neigh[i]]:knownoff|=1<<k
            ps=[w for w in WP if w&knownon==knownon and not w&knownoff]
            if not ps:return False
            for k,(i,j) in enumerate(wpairs):
                if (knownon|knownoff)>>k&1:continue
                x,y=neigh[i],neigh[j]
                for want,X in [(True,E),(False,N)]:
                    if all(bool(w>>k&1)==want for w in ps):
                        X[x].add(y); X[y].add(x); add+=1
        if not add:return True

def fano_control():
    L=[{i,(i+1)%7,(i+3)%7} for i in range(7)]
    V=[(p,i) for i,l in enumerate(L) for p in sorted(l)]
    adj=lambda a,b:a[0] not in L[b[1]] and b[0] not in L[a[1]]
    Ns={v:{w for w in V if adj(v,w)} for v in V}
    assert all(len(Ns[v])==8 for v in V)
    p=V[0]
    labels=next(q for q in permutations(sorted(Ns[p]))
                if all(bool(W[i]>>j&1)==adj(q[i],q[j]) for i,j in wpairs))
    masks={sum(1<<i for i,w in enumerate(labels) if adj(v,w)):v
           for v in V if v!=p and v not in Ns[p]}
    assert len(masks)==12 and SQ in masks
    A=tuple(sorted(masks))
    relabel=list(labels)+[p]+[masks[t] for t in A]
    E,N,D=start(A)
    literalD=set(S)|{8}|{i for i in range(9,len(relabel))
                         if any(adj(relabel[i],relabel[j]) for j in S)}
    assert D==literalD
    assert propagate(E,N)
    assert all(E[i]=={j for j,v in enumerate(relabel) if adj(relabel[i],v)}
               for i in range(21))
    literal=list(targets(E,N,D))
    assert len(literal)==2 and all(len(E[i]&D)==6 for i in literal)
    print('Fano positive-double-cone control',A,[(i,len(E[i]&D)) for i in literal])
    return A

FANO=fano_control()
C=covers((SQ,),tuple(2-int(f in Fs[SQ]) for f in range(28)))
assert FANO in C
counts=[0,0,0,0]
for A in sorted(C):
    E,N,D=start(A)
    if list(targets(E,N,D)):counts[0]+=1;continue
    if not propagate(E,N):counts[1]+=1;continue
    if list(targets(E,N,D)):counts[2]+=1;continue
    counts[3]+=1
    print('UNRESOLVED',A)
print(len(types),len(C),counts)
assert (len(types),len(C),counts)==(90,1361,[1342,18,1,0])
