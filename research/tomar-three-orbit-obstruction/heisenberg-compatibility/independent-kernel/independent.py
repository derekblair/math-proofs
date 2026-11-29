from itertools import combinations, product
from collections import Counter, defaultdict

P=list(product(range(3),repeat=3))
def sym(a,b):
    x,y,z=a; u,v,w=b
    return (x+u)%3,(y+v)%3,(z+w+2*(x*v-y*u))%3
def orient(t):
    return min(t,tuple(-a%3 for a in t))
D=sorted({orient(v) for v in P[1:]})
B=[sorted({tuple(sorted(P.index(sym(a,d)) for d in ((0,0,0),g,sym(g,g)))) for a in P}) for g in D]
pts=[set(b) for row in B for b in row]
assert len(D)==13 and all(len(row)==9 and sorted(i for b in row for i in b)==list(range(27)) for row in B)
assert Counter(e for row in B for b in row for e in combinations(b,2))==Counter(combinations(range(27),2))
bits=[sum(1<<i for i in z) for z in pts]
ALL=(1<<27)-1
def trans(ts):
    def visit(i,used,chosen):
        if i==9:
            yield chosen; return
        for b in ts[i]:
            if not (bits[b]&used):
                yield from visit(i+1,used|bits[b],chosen+(b,))
    yield from visit(0,0,())
def res(ids,masks):
    at=defaultdict(list)
    for j,r in enumerate(masks):
        for i in r:
            at[i].append(j)
    T=[sum(1<<a for a in r) for r in masks]
    def visit(free,ch):
        if not free:
            yield ch; return
        b=(free&-free).bit_length()-1
        for j in at[b]:
            if free&T[j]==T[j]:
                yield from visit(free^T[j],ch+(j,))
    return list(visit(sum(1<<i for i in ids),()))
def connected(C):
    have={0}
    for _ in range(27):
        for t in C:
            if pts[t]&have:
                have.update(pts[t])
    return len(have)==27
def orbit(C,E):
    vals=set()
    for a,b,c,d,e,f in product(range(3),repeat=6):
        det=(a*d-b*c)%3
        if not det: continue
        q=[D.index(orient(((a*x+b*y)%3,(c*x+d*y)%3,(det*z+e*x+f*y)%3))) for x,y,z in D]
        vals.add(tuple(sorted((tuple(sorted(q[i] for i in C)),tuple(sorted(q[i] for i in E))))))
    return vals
def run():
    valid={}; conn={}; hist=Counter()
    for C in combinations(range(13),4):
        tc=[tuple(range(9*j,9*j+9)) for j in range(13) if j not in C]
        T=list(trans(tc)); Rs=res(sum(tc,()),T)
        K=connected([i for j in C for i in range(9*j,9*j+9)])
        hist[K,len(T),len(Rs)]+=1
        if Rs:
            valid[C]=(T,Rs)
            if K:conn[C]=(T,Rs)
    assert hist==Counter({(False,135,375):4,(True,0,0):702,(True,135,81):9})
    actual={tuple(i for i,(x,y,z) in enumerate(D) if (a*x+b*y+c*z)%3==0) for a,b,c in D}
    assert set(valid)==actual
    print('directions',D)
    print('histogram',sorted(hist.items()))
    assert all(len(set(a)&set(b))==1 for a,b in combinations(valid,2))
    pairs=set(combinations(conn,2)); reps=[]
    while pairs:
        C,E=min(pairs); O=orbit(C,E)
        assert O<=set(combinations(conn,2))
        pairs-=O; reps.append((C,E));print('orbit',C,E,len(O))
    for C,E in reps:
        T,R=conn[C]; U,S=conn[E]; j=next(i for i in range(117) if i//9 not in C)
        A={r for r in range(len(T)) if j in T[r]}
        M=[{i for i,b in enumerate(U) if len(set(a)&set(b))<=1} for a in T]
        print('actual pairs',sum(all(set(s)<=M[r] for r in t) for t in R for s in S))
        print('anchor',j,len(A),'could cover',sum(any(set(s)<=M[r] for s in S) for r in A))
        if any(any(set(s)<=M[r] for s in S) for r in A):
            # Necessary condition from two first-line transversals.
            print('min incompatible if two anchors', min(len({(r,t) for R_ in R for r in R_ for t in R_ if j in T[r] and k in T[t] and any(set(s)<=M[r]&M[t] for s in S)}) for k in range(117) if k//9 not in C))
    return reps,conn
if __name__=='__main__':run()
