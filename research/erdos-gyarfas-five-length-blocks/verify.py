from itertools import product

def dy(x):return x>=4 and x&(x-1)==0

def model():
    X={4,14,15,16,23};Y={14,15,16,21,23,25,28,30};n,m=25,31
    N=2*(n+m)+13
    assert min(X|Y)>=3 and len(X)==5 and max(X)<n and max(Y)<m
    assert all(not dy(v+j) for v in X|Y for j in (3,5,6,8))
    assert all(not dy(x+y+j) for x in X for y in Y for j in (6,8,9))
    old=[]
    def record(T,J):
        out=[]
        for j in J:
            W={z+j for z in T if dy(z+j)}
            assert W,(T,j)
            out.append((j,min(W)))
        return out
    for Z in (X,Y): old.append(record(Z,(0,1,2,4)))
    old.append(record({x+y for x in X for y in Y},(0,1,2,3,4,5,7)))
    print('Old offset witnesses:',old)
    K=(N-1)//(min(n,m)-1)
    P=[{0}];Q=[{0}]
    for _ in range(K):
        P.append({x+y for x in P[-1] for y in X})
        Q.append({x+y for x in Q[-1] for y in Y})
    checked=0
    for a,b in product(range(K+1),repeat=2):
        k=a+b;M=a*n+b*m
        if k<2 or M-k>=N:continue
        J=[j for j in range(k+1) if M-k+j<N]
        if 2*M+1<N:J.append(k+1)
        if (a,b)==(0,2):assert 3 not in J
        if (a,b)==(5,0):assert J==list(range(5))
        out=record({u+v for u in P[a] for v in Q[b]},J)
        checked+=len(J)
        print('Exact ring witnesses',a,b,out)
    print('Arithmetic model passes all',checked,'licensed new-ring offsets')

def graph(n,E):
    g=[set() for _ in range(n)]
    for i,j in E:
        assert i!=j and j not in g[i]
        g[i].add(j);g[j].add(i)
    return g

def portal(g,s,t):
    def go(v,seen,l):
        if v==t:T.add(l);return
        for w in g[v]-seen:go(w,seen|{w},l+1)
    T=set();go(s,{s},0);return T

def cycle(g):
    R=set()
    for s in range(len(g)):
        def go(v,seen,l):
            if l>=3 and s in g[v]:R.add(l)
            for w in g[v]-seen:
                if w>s:go(w,seen|{w},l+1)
        go(s,{s},1)
    return R

# Positive-cycle toy inputs test the literal seam calculus only, not a
# dyadic-free existence claim. First tile has adjacent portals.
adjacent=(6,[(i,j) for i in range(4) for j in range(i+1,4) if (i,j)!=(0,1)]+[(0,4),(4,5),(5,1)],(4,5))
near=(4,[(0,2),(0,3),(1,2),(1,3),(2,3)],(0,1))
separated=(8,[(i,j) for i in range(8) for j in range(i+1,8) if (i^j).bit_count()==1 and (i,j)!=(0,1)],(0,1))
atoms=(adjacent,near,separated)
base=[]
for n,E,(s,t) in atoms:
    G=graph(n,E)
    assert len(G[s])==len(G[t])==2 and all(len(g)==3 for i,g in enumerate(G) if i not in (s,t))
    base.append((portal(G,s,t),cycle(G)))
checks=0
for k in (2,3):
    for A in product(range(len(atoms)),repeat=k):
        M=sum(atoms[i][0] for i in A)
        for kind in list(product((0,1),repeat=k))+[(2,)+(1,)*(k-1)]:
            if k==2 and kind==(0,0):continue
            ports=[];E=[];offset=0
            for i in A:
                n,ed,(s,t)=atoms[i]
                E.extend((u+offset,v+offset) for u,v in ed)
                ports.append((s+offset,t+offset))
                offset+=n
            p=list(range(M+1))
            for i,h in enumerate(kind):
                v=ports[i][1];u=ports[(i+1)%k][0]
                if h==0:p[u]=v
                elif h==1:E.append((u,v))
                else:E.extend([(u,M),(M,v)])
            uniq={j:i for i,j in enumerate(sorted(set(p[:M+kind.count(2)])))}
            G=graph(len(uniq),[(uniq[p[u]],uniq[p[v]]) for u,v in E])
            assert len(G)==M-kind.count(0)+kind.count(2)
            assert sum(len(g)==2 for g in G)==kind.count(2) and min(map(len,G))==3-kind.count(2)
            expected=set.union(*(base[i][1] for i in A))
            expected|={sum(t)+sum(kind) for t in product(*(base[i][0] for i in A))}
            assert cycle(G)==expected
            checks+=1
print('Literal ring joins including adjacent and common-neighbor portals:',checks)

def AP(a,d):
    T={a,a+d,a+2*d}
    if {1,3}<=T:return False # C4 via literal portal edge and alternate 3-path
    P={x+y for x in T for y in T}
    Q={x+y for x in P for y in T}
    return all(any(dy(x+j) for x in P) for j in (1,3)) and all(any(dy(x+j) for x in Q) for j in range(4))
assert all(not AP(a,d) for a in range(1,150) for d in range(1,150))
print('AP case check:',149**2,'independent integer controls')
model()
