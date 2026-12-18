from itertools import combinations,permutations
import sys
ABSENT={(0,1),(0,2),(1,3),(2,3),(4,5)}
P=[x for x in combinations(range(6),2) if x not in ABSENT]
K=tuple(combinations(range(4),2))
AUT=[tuple(P.index(tuple(sorted((p[a],p[b])))) for a,b in P)
     for p in permutations(range(6)) if {tuple(sorted((p[a],p[b]))) for a,b in ABSENT}==ABSENT]
assert len(AUT)==16

def realize(row):
    _,n,q,*nums=row.split();n=int(n);q=int(q);nums=list(map(int,nums))
    O=list(zip(*(iter(nums[:3*n]),)*3));E=list(zip(*(iter(nums[3*n:]),)*2));assert len(E)==9
    nxt=10;tag={}
    def nn():
        nonlocal nxt
        z=nxt;nxt+=1;return z
    T={v for a,b,x in O for v in (a,b,x)}
    rem=[a for a in range(10) if a not in T]
    for j,t in enumerate(rem):tag[j]=t
    assert len(rem)+n==6
    for i,(a,b,x) in enumerate(O,start=len(rem)):
        root=i if x==-1 else nn()
        u,v=nn(),nn();tag[u],tag[v]=a,b;E.extend([(root,u),(root,v)])
        if x!=-1:
            u=nn();tag[u]=x;E.extend([(i,root),(i,u)])
    assert len(E)==17 and len(tag)==10
    return E,tag,q

def key(E,tag,q):
    G=[[] for _ in range(18)]
    for a,b in E:G[a].append(b);G[b].append(a)
    def side(u,p):
        if u in tag:return 1<<tag[u]
        return sum(side(v,u) for v in G[u] if v!=p)
    cuts=[side(a,b) for a,b in E]
    def act(word,p):
        x=0
        for i in range(10):
            if word>>i&1:x|=1<<p[i]
        return min(x,x^1023)
    return min((tuple(sorted(act(m,p) for m in cuts)),act(cuts[q],p)) for p in AUT)

def cases(E,tag,q,length):
    G=[[] for _ in range(18)];off={}
    def new():
        x=len(G);G.append([]);return x
    def edge(a,b):
        G[a].append(b);G[b].append(a)
    for i,(a,b) in enumerate(E):
        if i!=q:edge(a,b);continue
        x=a
        for j in range(length):
            y,u=new(),new();edge(x,y);edge(y,u);off[u]=j;x=y
        edge(x,b)
    H=[0]*10;R=[0]*length
    def walk(u,p,c):
        if u in tag:
            H[tag[u]]=c;yield;return
        if u in off:
            R[off[u]]=c;yield;return
        a,b=[x for x in G[u] if x!=p]
        for u0 in (1,2,3):
            if c==u0:continue
            for _ in walk(a,u,u0):yield from walk(b,u,c^u0)
    root=min(tag)
    for c in (1,2,3):
        H[tag[root]]=c
        for _ in walk(G[root][0],root,c):
            yield tuple(H),tuple(R)

def columns(H):
    return [((c<<(2*a))^(c<<(2*b)))&1023 for c,(a,b) in zip(H,P)]
def affine_base(H):
    x=0
    for c,(a,b) in zip(H,P):
        t,u=[i for i in (1,2,3) if i!=c]
        x^=((t<<(2*a))^(u<<(2*b)))&1023
    return x
def gaussian(c):
    B=[0]*10
    for x in c:
        while x:
            j=x.bit_length()-1
            if not B[j]:B[j]=x;break
            x^=B[j]
    return B


def certificate(E,tag,q):
    separation={}
    for H,_ in cases(E,tag,q,2):
        C=columns(H);B=gaussian(C)
        assert not all(B)
        if sum(map(bool,B))!=9:continue
        z=1<<B.index(0)
        for i,y in enumerate(B):
            if (z&y).bit_count()%2:z|=1<<i
        Z=tuple((z>>(2*i))&3 for i in range(6))
        for a,b in K:
            if Z[a]!=Z[b]:separation.setdefault((a,b),(a,b,H,Z))
        if len(separation)==6:break
    assert len(separation)==6
    seam={p:set() for p in permutations(range(4))}
    proof=[]
    for H,hh in cases(E,tag,q,4):
        proof.append((H,hh))
        base=affine_base(H);B=gaussian(columns(H));R={base}
        for v in B:
            if v:R|={x^v for x in R}
        for p in list(seam):
            Q=0
            for c,m in zip(hh,p):Q^=c<<(2*m)
            Z=seam[p];Z.update(x^Q for x in R)
            if len(Z)==1024:del seam[p]
        if not seam:break
    assert not seam
    return {"edges":E,"tags":list(sorted(tag.items())),"long":q,
            "separating":list(separation.values()),"length4":proof}

if __name__=="__main__":
    import json
    out=[];S=set()
    for L in open(sys.argv[1]):
        E,t,q=realize(L);K0=key(E,t,q);assert K0 not in S;S.add(K0)
        C=certificate(E,t,q);out.append(C)
    assert len(out)==31 and max(len(c["length4"]) for c in out)==74
    json.dump(out,sys.stdout)
