from collections import Counter
from itertools import combinations, permutations, product
from random import Random

def greedy(rows,r):
    c=[]; tag=[]
    for row in rows:
        j=next((j for j,z in enumerate(c) if len(row^z)<=2*r),len(c))
        if j==len(c): c.append(row)
        tag.append(j)
    return c,tag

def forest_confusion_apex(true,rows,true_type,recovered,rec_type,r):
    # Independent literal union plus constructive spanning forest bound.
    k=len(true)
    root_idx=[rows.index(c) for c in recovered]
    root_types=[true_type[i] for i in root_idx]
    A=set().union(*(rows[i]^true[true_type[i]] for i in root_idx))
    par=list(range(k))
    def find(i):
        while par[i]!=i: i=par[i]
        return i
    for j,t in zip(rec_type,true_type):
        u=root_types[j]
        D=true[t]^true[u]
        assert len(D)<=4*r
        t0,u0=find(t),find(u)
        if t0!=u0: par[t0]=u0; A|=D
    assert len(A)<=r*len(recovered)+4*r*max(0,k-1)
    for i,row in enumerate(rows):
        assert (row^recovered[rec_type[i]]) <= (row^true[true_type[i]])|A
    return A

def host_td(W,rows,res,A):
    # Test fixture: true residual pairs lie on a path on W. Add A to
    # every bag, then attach left residual vertices as leaves explicitly.
    nb=len(rows); bags=[tuple(sorted(set((nb+j,nb+j+1))|{nb+h for h in A})) for j in range(max(0,W-1))]
    if not bags: bags=[tuple(range(nb,nb+W))]
    children=[[i+1] if i+1<len(bags) else [] for i in range(len(bags))]
    for i,R in enumerate(res):
        support={nb+j for j in R}
        j=next(j for j,B in enumerate(bags) if support<=set(B))
        children[j].append(len(bags))
        bags.append(tuple(sorted({i}|support))); children.append([])
    return bags,children

def dp(bags,children,P,U,E):
    # P: residual pattern graph, U allowed host images by role,
    # E symmetric dictionary of nonzero weights.
    allmask=(1<<len(U))-1
    PN=[[] for _ in U]
    for a,b in P: PN[a].append(b); PN[b].append(a)
    def base(B): return {((-1,)*len(B),0):1}
    def align(B,T,C):
        B=list(B)
        for v in sorted(set(B)-set(C)):
            i=B.index(v); T2=Counter()
            for (lab,F),x in T.items():
                p=lab[i]; z=x; M=F
                if p>=0:
                    M|=1<<p
                    for q in PN[p]:
                        if F>>q&1: continue
                        if q not in lab:
                            z=0; break
                        z*=E.get((v,B[lab.index(q)]),0)
                        if not z: break
                if z: T2[(lab[:i]+lab[i+1:],M)]+=z
            B.pop(i); T=T2
        for v in sorted(set(C)-set(B)):
            i=sum(b<v for b in B); T2=Counter()
            for (lab,F),x in T.items():
                for p in [p for p,A in enumerate(U) if v in A and p not in lab and not F>>p&1]+[-1]:
                    T2[(lab[:i]+(p,)+lab[i:],F)]+=x
            B.insert(i,v); T=T2
        assert tuple(B)==C
        return T
    def go(t):
        B=bags[t]; T=None
        for c in children[t]:
            S=align(bags[c],go(c),B)
            if T is None: T=S; continue
            S2=Counter()
            for (lab,F),z in S.items(): S2[lab,F]+=z
            Q=Counter()
            for (lab,F),x in T.items():
                sub=allmask^F
                while True:
                    if S2[lab,sub]: Q[lab,F|sub]+=x*S2[lab,sub]
                    if sub==0: break
                    sub=(sub-1)&(allmask^F)
            T=Q
        return align((),base(()),B) if T is None else T
    return align(bags[0],go(0),()).get(((),allmask),0)

def count(W,rows,motif,r,true,tt,induced=False):
    a,b,edges=motif
    missing=[ij for ij in product(range(a),range(b)) if ij not in edges] if induced else []
    specs=[(i,j,1) for i,j in edges]+[(i,j,0) for i,j in missing]
    C,T=greedy(rows,r); assert len(C)<=len(true)
    A=forest_confusion_apex(true,rows,tt,C,T,r)
    res=[row^C[t] for row,t in zip(rows,T)]
    bags,ch=host_td(W,rows,res,A); nl=len(rows)
    Ew={}
    for i,xs in enumerate(res):
        for j in xs: Ew[i,nl+j]=Ew[nl+j,i]=1 if j in rows[i] else -1
    total=0
    for t in product(range(len(C)),repeat=a):
        left=[{i for i,u in enumerate(T) if u==z} for z in t]
        for mask in range(1<<len(specs)):
            U=left+[set(range(nl,nl+W)) for _ in range(b)]
            P=[]; sign=1
            for q,(i,j,w) in enumerate(specs):
                if mask>>q&1: P.append((i,a+j)); sign*=2*w-1
                else: U[a+j]&={nl+h for h in range(W) if (h in C[t[i]])==bool(w)}
            total+=sign*dp(bags,ch,P,U,Ew)
    return total

def literal(W,rows,motif,induced=False):
    a,b,edges=motif
    return sum(all(R[j] in rows[L[i]] for i,j in edges) and
               (not induced or all(((i,j) in edges)==(R[j] in rows[L[i]]) for i,j in product(range(a),range(b))))
               for L in permutations(range(len(rows)),a) for R in permutations(range(W),b))

if __name__=='__main__':
    rng=Random(82025)
    shapes=[(0,0,[]),(0,2,[]),(2,0,[]),(3,3,[(0,0),(1,1),(1,2)]),
            (2,2,list(product(range(2),repeat=2))),
            (3,3,[(i,j) for i in range(3) for j in (i,(i+1)%3)]),
            (2,3,list(product(range(2),range(3))))]
    checked=0
    for trial in range(20):
        W=rng.randrange(3,6); nl=rng.randrange(3,7)
        k=rng.choice([1,1,2]); r=2
        true=[{j for j in range(W) if rng.randrange(2)} for _ in range(k)]
        tt=[rng.randrange(k) for _ in range(nl)]
        rows=[]
        for t in tt:
            j=rng.randrange(W-1)
            E=rng.choice([set(),{j},{j+1},{j,j+1}]); rows.append(true[t]^E)
        for motif in shapes:
            assert count(W,rows,motif,r,true,tt)==literal(W,rows,motif)
            checked+=1
    print('PASS recovered raw hosts, signed injective TD expansion against a literal independent count:',checked)
    forced=0
    for trial in range(7):
        W=4; true=[{0,1,3}]; tt=[0]*4
        rows=[true[0]^rng.choice([set(),{0,1},{1},{2,3},{3}]) for _ in tt]
        for motif in shapes:
            assert count(W,rows,motif,2,true,tt,True)==literal(W,rows,motif,True)
            forced+=1
    print('PASS exact forced nonedges (induced embeddings):',forced)
    print('Includes empty motif, isolated roles, disconnected motif, C4, C6, and K2,3')

    W=4
    C=[{0,1,2,3}]
    tt=[0]*4
    motif=(4,4,[(i,j) for i in range(4) for j in (i,(i+1)%4)])
    rows=[{i,(i+1)%4} for i in range(4)]
    assert count(W,rows,motif,2,C,tt)==literal(W,rows,motif)==8
    print('PASS exact C8 with literal injectivity:',8)
